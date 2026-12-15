# Reproducing the compiler measurements

Companion to [Compiler architecture options](compiler-options.md).
All probes used revision `1c95e0b`, Linux x86-64, AMD Ryzen 9 9950X as
reported by the guest, rustc and Cargo 1.99.0. Wall-clock times on a shared
machine can vary. A separate run supplies each group of columns. Trials with
the same index across different runs are independent. All measurements use
application roots. The loader parses tests in reachable files before
filtering them out. The reparse probe also sees their complete source.
Semantic checking, lowering and ownership exclude test bodies. The input projects
have no source dependencies. The experiment on loan replay used a disposable
archive. The two earlier timing probes were temporary Cargo examples and
changed no compiler source.

## Setup

Use Bash with GNU sed, Python 3 and a populated Cargo cache. Start at the
repository root. Use a new directory for each attempt. Keep the extracted
tree separate from the checkout.

```sh
set -eo pipefail
export CARGO_BUILD_JOBS=2 RUST_TEST_THREADS=2 CARGO_INCREMENTAL=0
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
trial_dir=$(mktemp -d)
git archive 1c95e0b | tar -x -C "$trial_dir"
cd "$trial_dir"
mkdir -p crates/memobits-cli/examples
inputs=(examples/topics/basics examples/apps/mini-games examples/guide)
```

## Phase probe

Save as `crates/memobits-cli/examples/phase_probe.rs`. The application
resolution timer includes loading sources. The separate parser timer discards
a freshly parsed tree per loaded module. It excludes I/O. The two final paths
use the same resolution in each trial. Their timers include dropping the IR.
Alternating their order reduces warm-cache bias. Two warmups precede ten
reported trials.

```rust
use memobits_analysis::{check_resolved_types, lower_resolved};
use memobits_ownership::check_ownership;
use memobits_project::Project;
use memobits_resolve::{resolve, Target};
use std::time::Instant;

fn main() {
    for name in std::env::args().skip(1) {
        let project = Project::load(&name, None).unwrap();
        for trial in 0..12 {
            let t = Instant::now();
            let r = resolve(&project, Target::Application);
            assert!(r.diagnostics.is_empty());
            let resolve_us = t.elapsed().as_micros();
            let t = Instant::now();
            for m in r.modules.values() {
                let p = memobits_syntax::parse(m.id, &m.text);
                assert!(p.diagnostics.is_empty());
            }
            let parse_us = t.elapsed().as_micros();
            let mut times = [0; 2];
            for i in [trial % 2, 1 - trial % 2] {
                let t = Instant::now();
                if i == 0 {
                    assert!(check_resolved_types(&project, &r).is_empty());
                }
                let ir = lower_resolved(&project, &r).unwrap();
                assert!(check_ownership(&ir).is_empty());
                drop(ir);
                times[i] = t.elapsed().as_micros();
            }
            if trial >= 2 {
                println!("{name},{trial},{resolve_us},{parse_us},{},{}", times[0], times[1]);
            }
        }
    }
}
```

## IR probe

Save as `crates/memobits-cli/examples/ir_probe.rs`. The program is lowered
once per input. The public move, loan and combined checks include their
own validation. These timings cannot be added to recover the combined time.

```rust
use memobits_analysis::lower_resolved;
use memobits_ownership::check_ownership;
use memobits_project::Project;
use memobits_resolve::{resolve, Target};
use std::time::Instant;

fn main() {
    for name in std::env::args().skip(1) {
        let project = Project::load(&name, None).unwrap();
        let r = resolve(&project, Target::Application);
        let ir = lower_resolved(&project, &r).unwrap();
        for trial in 0..12 {
            let mut times = [0; 2];
            for i in [trial % 2, 1 - trial % 2] {
                let t = Instant::now();
                if i == 0 {
                    ir.validate().unwrap();
                } else {
                    assert!(check_ownership(&ir).is_empty());
                }
                times[i] = t.elapsed().as_nanos();
            }
            if trial >= 2 {
                println!("{name},{trial},{},{}", times[0], times[1]);
            }
        }
    }
}
```

```sh
sed -e 's/use memobits_ownership::check_ownership;/use memobits_ownership::{check_loans, check_moves};/' \
    -e 's/ir.validate().unwrap();/assert!(check_moves(\&ir).is_empty());/' \
    -e 's/check_ownership(/check_loans(/' \
    crates/memobits-cli/examples/ir_probe.rs > crates/memobits-cli/examples/loan_probe.rs
for probe in phase ir loan; do
  nice -n 18 cargo run --locked --offline -p memobits-cli --example "${probe}_probe" -- "${inputs[@]}" > "$probe.csv"
done
```

Combine the outputs by project and trial number. The first two fields
identify the input and trial. Durations have the units indicated in the header.
The summary tables use the average of the middle two sorted values per column.

```csv
project,trial,resolve_us,reparse_us,types_lower_ownership_us,lower_ownership_us,validate_ns,ownership_ns,moves_ns,loans_ns
examples/topics/basics,2,928,438,3438,3047,159221,2067729,191433,1801525
examples/topics/basics,3,997,438,3268,3093,208626,2202535,211240,1806484
examples/topics/basics,4,828,442,3332,3246,136739,2077207,158932,1714920
examples/topics/basics,5,968,434,3391,3284,190791,2143914,244814,1919418
examples/topics/basics,6,972,446,3535,3085,163961,2294720,164482,1769534
examples/topics/basics,7,869,452,3351,3178,172106,2308575,205310,1767480
examples/topics/basics,8,829,420,3388,3133,141990,2081455,162588,1711936
examples/topics/basics,9,828,429,3445,3143,176414,2077678,212172,1832974
examples/topics/basics,10,839,422,3377,3005,134685,2180954,165975,1737734
examples/topics/basics,11,836,431,3305,3097,164182,2063462,195621,1750608
examples/apps/mini-games,2,35193,20851,1544966,1421978,24998985,1241980378,31023445,1185327143
examples/apps/mini-games,3,33548,21396,1534552,1416879,27775387,1250256766,32826943,1180057564
examples/apps/mini-games,4,35815,21629,1565350,1388731,25604764,1226778143,31699796,1195729659
examples/apps/mini-games,5,36098,26917,1610606,1515107,26838202,1221776632,33488988,1213557272
examples/apps/mini-games,6,35197,20818,1606684,1441501,24555845,1225784209,32117188,1188978874
examples/apps/mini-games,7,35357,21651,1560612,1439287,38439562,1216638884,32767369,1203998123
examples/apps/mini-games,8,35782,21090,1569542,1464962,28290805,1242090697,31982022,1182642663
examples/apps/mini-games,9,35134,20569,1563899,1436988,27037990,1209011185,33121331,1183951474
examples/apps/mini-games,10,34366,21698,1564814,1455097,25872000,1225519346,31501280,1173141253
examples/apps/mini-games,11,35625,21845,1553768,1422662,25841703,1222905993,33267939,1176346740
examples/guide,2,17353,14727,37922,33036,1477651,23929467,1654756,21421063
examples/guide,3,17064,14444,38729,33396,1618739,24416921,1824919,21360017
examples/guide,4,18974,14670,40418,32816,1467010,23907886,1801775,21746039
examples/guide,5,18298,14522,36877,33203,1657221,25031818,1832343,21211836
examples/guide,6,17359,14462,39764,38257,1681998,24433614,2053472,21408219
examples/guide,7,18799,23209,39498,34323,1643305,24347460,1817926,21371660
examples/guide,8,18409,14882,38311,36595,1500093,24097306,1795924,21428578
examples/guide,9,17943,14879,39545,34046,1614720,24048173,1841551,21559736
examples/guide,10,18888,16517,38649,33108,1470788,25026707,1690664,21464836
examples/guide,11,17362,15051,44610,34504,1564866,24633362,1840569,21971637
```

## Isolated loan replay trials

The experiment copies the ownership crate twice. `reuse` replaces the second
transfer in diagnostic replay with the already computed next state. `scratch`
also supplies an empty temporary map during that transfer. The fixed-point
analysis and the real loan metadata consulted by conflict detection are
unchanged. Run these edits only in the extracted tree. The additional local
crates require Cargo to update the disposable lockfile.

```sh
for variant in reuse scratch; do
  cp -R crates/memobits-ownership "crates/$variant"
  sed -i "s/^name = \"memobits-ownership\"/name = \"$variant\"/" "crates/$variant/Cargo.toml"
  echo "$variant = { path = \"../$variant\" }" >> crates/memobits-analysis/Cargo.toml
done
python3 - <<'PY'
from pathlib import Path
for name in ['reuse','scratch']:
    file = Path('crates', name, 'src/loans/mod.rs')
    src = file.read_text()
    start = src.index('            transfer_provenance(', src.index('explain.attach('))
    end = src.index('            );', start) + len('            );')
    src = src[:start] + '            state = after_state;' + src[end:]
    if name == 'scratch':
        assert src.count('&mut infos.clone()') == 1
        src = src.replace('&mut infos.clone()', '&mut HashMap::new()')
    file.write_text(src)
PY
mkdir -p crates/memobits-analysis/examples
```

Save as `crates/memobits-analysis/examples/compare.rs`. The probe rotates
the order among three implementations on one immutable program. It discards
three warmups and checks diagnostic equality outside the timer.

```rust
use memobits_analysis::lower_resolved;
use memobits_ownership::check_loans;
use memobits_project::Project;
use memobits_resolve::{resolve, Target};
use std::time::Instant;

fn main() {
    for name in std::env::args().skip(1) {
        let project = Project::load(&name, None).unwrap();
        let r = resolve(&project, Target::Application);
        let ir = lower_resolved(&project, &r).unwrap();
        let expected = check_loans(&ir);
        let passes = [check_loans, reuse::check_loans, scratch::check_loans];
        for trial in 0..15 {
            let mut times = [0; 3];
            for step in 0..3 {
                let i = (trial + step) % 3;
                let t = Instant::now();
                let actual = passes[i](&ir);
                times[i] = t.elapsed().as_nanos();
                assert_eq!(actual, expected);
            }
            if trial >= 3 {
                println!("{name},{trial},{},{},{}", times[0], times[1], times[2]);
            }
        }
    }
}
```

```sh
nice -n 18 cargo run --offline -p memobits-analysis --example compare -- "${inputs[@]}" > compare.csv
for variant in reuse scratch;do
  sed -i "s/memobits_ownership/$variant/g" crates/$variant/tests/*.rs
  nice -n 18 cargo test --offline -p "$variant" > "$variant.log" 2>&1
done
nice -n 18 cargo run --offline --release -p memobits-analysis --example compare -- "${inputs[@]}" >release.csv 2>release.log
```

The first two columns identify the project and trial. Remaining columns
are nanoseconds. Compute the reduction as `100 * (1 - median(candidate) /
median(baseline))`. The test suites ran separately from the timed loops.

### Debug

```csv
project,trial,baseline_ns,reuse_ns,scratch_ns
examples/topics/basics,3,1907186,1904589,1578442
examples/topics/basics,4,1799701,1686576,1531743
examples/topics/basics,5,1927022,1762591,1505523
examples/topics/basics,6,1816593,1673452,1520422
examples/topics/basics,7,1872520,1713428,1517837
examples/topics/basics,8,1801555,1736361,1803669
examples/topics/basics,9,1853263,1954374,1605283
examples/topics/basics,10,1867940,1691917,1540249
examples/topics/basics,11,1787518,1876737,1494973
examples/topics/basics,12,1819739,1645469,1524961
examples/topics/basics,13,1878851,1731782,1510062
examples/topics/basics,14,1929458,1719209,1558625
examples/apps/mini-games,3,1141831201,1110163136,1021299117
examples/apps/mini-games,4,1141539088,1100678968,996923824
examples/apps/mini-games,5,1155615559,1128088703,1007602886
examples/apps/mini-games,6,1157118629,1118153992,984844847
examples/apps/mini-games,7,1130095927,1102550897,993631613
examples/apps/mini-games,8,1154862051,1114516808,995605354
examples/apps/mini-games,9,1141913778,1090745709,1017595175
examples/apps/mini-games,10,1139848723,1122666264,1013261912
examples/apps/mini-games,11,1147210376,1114808950,1017034241
examples/apps/mini-games,12,1143127798,1108442083,999311618
examples/apps/mini-games,13,1139337904,1105254149,999571211
examples/apps/mini-games,14,1145639459,1110825890,1002743003
examples/guide,3,21959383,20785037,19268282
examples/guide,4,20966853,20147710,19114972
examples/guide,5,21084476,20591310,18883093
examples/guide,6,20915855,20499436,19241782
examples/guide,7,21369295,20536868,18858997
examples/guide,8,21434699,21032356,19086047
examples/guide,9,21522716,20356586,19062252
examples/guide,10,21123349,20422761,19005174
examples/guide,11,21195145,20532058,19118849
examples/guide,12,20978765,20334454,19122346
examples/guide,13,21275788,20919923,19697175
examples/guide,14,20986059,21020303,18935571
```

### Release

```csv
project,trial,baseline_ns,reuse_ns,scratch_ns
examples/topics/basics,3,287755,275372,234745
examples/topics/basics,4,278348,263089,219646
examples/topics/basics,5,284439,248952,212112
examples/topics/basics,6,274570,245796,230167
examples/topics/basics,7,274119,249052,209537
examples/topics/basics,8,265684,243551,212072
examples/topics/basics,9,262919,290761,279210
examples/topics/basics,10,295249,257778,214767
examples/topics/basics,11,285201,254212,215538
examples/topics/basics,12,322441,281764,225428
examples/topics/basics,13,268950,246738,218284
examples/topics/basics,14,286393,270403,212542
examples/apps/mini-games,3,257624962,169350819,156577017
examples/apps/mini-games,4,186809973,175074798,160020273
examples/apps/mini-games,5,187447571,171877368,162253066
examples/apps/mini-games,6,187320461,170443580,155455551
examples/apps/mini-games,7,187202367,169111485,162895754
examples/apps/mini-games,8,186276882,170739632,157212762
examples/apps/mini-games,9,186176282,170397353,156437793
examples/apps/mini-games,10,186155052,176688618,155818068
examples/apps/mini-games,11,190621076,170718151,155977972
examples/apps/mini-games,12,187329468,172376525,156039277
examples/apps/mini-games,13,187956706,170023806,155592601
examples/apps/mini-games,14,188589757,172919774,159080372
examples/guide,3,4450495,3221607,3073175
examples/guide,4,3519091,3267633,3215444
examples/guide,5,3572421,3420825,3208692
examples/guide,6,3702097,3315514,3122339
examples/guide,7,3528468,3313029,3214993
examples/guide,8,3559357,3647824,3300376
examples/guide,9,3564847,3326516,3139340
examples/guide,10,3478323,3281099,3118070
examples/guide,11,3821814,3506947,3238679
examples/guide,12,3796617,3250080,3073215
examples/guide,13,3478583,3410214,3115746
examples/guide,14,3429580,3341504,3140614
```
