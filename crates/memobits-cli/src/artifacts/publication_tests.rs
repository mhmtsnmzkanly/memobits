use super::*;

#[test]
fn publication_faults_preserve_previous_set() {
    let dir = std::env::temp_dir().join(format!("mb-publication-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let scratch = dir.join("staging");
    let outputs: Vec<_> = ["root", "dependencies", "world", "locator"]
        .map(|name| (dir.join(name), scratch.join(name)))
        .into();
    let member = |i, path: &Path| {
        if i == 1 {
            path.join("member")
        } else {
            path.to_owned()
        }
    };
    for (i, (dest, _)) in outputs.iter().enumerate() {
        if i == 1 {
            fs::create_dir(dest).unwrap();
        }
        fs::write(member(i, dest), [i as u8]).unwrap();
    }
    // Four staged writes, four backups and four installs.
    for fault in 0..=12 {
        let mut call = 4;
        let error = publish_set(
            &scratch,
            &outputs,
            || {
                for (i, (_, staged)) in outputs.iter().enumerate() {
                    if i == 1 {
                        fs::create_dir(staged).unwrap();
                    }
                    let path = member(i, staged);
                    if fault == i {
                        fs::write(&path, b"occupied").unwrap();
                    }
                    stage_file(&path, b"replacement")?;
                }
                Ok(())
            },
            |from, to| {
                let step = call;
                call += 1;
                if step == fault || (fault == 12 && (step == 11 || step == 18)) {
                    return Err(std::io::Error::other(format!("fault {step}")));
                }
                fs::rename(from, to)
            },
        )
        .unwrap_err()
        .to_string();
        if fault == 12 {
            assert!(
                error.contains("fault 11") && error.contains("fault 18"),
                "{error}"
            );
            assert!(error.contains("Restoration failed") && error.contains("0.bak"));
            assert_eq!(fs::read(scratch.join("0.bak")).unwrap(), [0]);
            assert!(!outputs[0].0.exists());
        } else {
            assert!(!scratch.exists());
        }
        for (i, (dest, _)) in outputs.iter().enumerate().skip(usize::from(fault == 12)) {
            assert_eq!(fs::read(member(i, dest)).unwrap(), [i as u8]);
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn publication_rejects_aliases_and_intervening_files() {
    let dir = std::env::temp_dir().join(format!("mb-publication-check-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    for name in ["app.WIT", "app.WiT", "app.JsOn"] {
        let dest = dir.join(name);
        fs::write(&dest, b"mine").unwrap();
        let err = write_build_artifact_set_atomically(&dest, b"", &[]).unwrap_err();
        assert!(err.to_string().contains("collides"));
        assert_eq!(fs::read(&dest).unwrap(), b"mine");
    }
    let scratch = dir.join("staging");
    for name in ["target.wasm", "target.wit", "target.json", "sidecar"] {
        let dest = dir.join(name);
        let staged = scratch.join("replacement");
        let outputs = [(dest.clone(), staged.clone())];
        let error = publish_set(
            &scratch,
            &outputs,
            || {
                stage_file(&staged, b"new")?;
                if name == "sidecar" {
                    fs::create_dir(&dest).unwrap();
                    fs::write(dest.join("file"), b"mine").unwrap();
                } else {
                    fs::write(&dest, b"mine").unwrap();
                }
                Ok(())
            },
            |_, _| panic!("must refuse before first rename"),
        )
        .unwrap_err();
        assert!(error.to_string().contains("changed while staging"));
        assert!(!scratch.exists());
        let file = if name == "sidecar" {
            dest.join("file")
        } else {
            dest
        };
        assert_eq!(fs::read(file).unwrap(), b"mine");
    }
    fs::remove_dir_all(dir).unwrap();
}
