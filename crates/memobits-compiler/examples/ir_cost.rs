//! Pre-pass application census. Keep IR facts separate from dynamic costs.
use memobits_compiler::Request;
use memobits_ir::InstructionKind;
use memobits_project::{PackageGraph, Project};
use memobits_resolve::Target;
use std::collections::BTreeMap;

fn main() {
    let root = std::env::args_os().nth(1).expect("application directory");
    let project = Project::load(root, None).expect("project");
    let graph = PackageGraph::load(project).expect("graph");
    let compilation = graph.compilation();
    let program = Request {
        compilation: &compilation,
        target: Target::Application,
        sources: &BTreeMap::new(),
    }
    .check()
    .program
    .expect("valid application");
    program.validate().expect("validated IR");
    println!(
        "name\tblocks\tlocals\tvalues\tinstructions\tcalls\tcopies\tmay_allocate\tmay_trap\twrites"
    );
    for f in &program.functions {
        let mut counts = [0usize; 6];
        for i in f.blocks.iter().flat_map(|b| &b.instructions) {
            let e = i.kind.effects();
            counts[0] += 1;
            counts[1] += usize::from(matches!(i.kind, InstructionKind::Call { .. }));
            counts[2] += usize::from(matches!(i.kind, InstructionKind::Copy { .. }));
            counts[3] += usize::from(e.allocates);
            counts[4] += usize::from(e.may_trap);
            counts[5] += usize::from(e.writes_memory);
        }
        println!(
            "{}::{}::{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            f.path.package,
            f.path.module.join("::"),
            f.path.name,
            f.blocks.len(),
            f.locals.len(),
            f.values.len(),
            counts[0],
            counts[1],
            counts[2],
            counts[3],
            counts[4],
            counts[5]
        );
    }
}
