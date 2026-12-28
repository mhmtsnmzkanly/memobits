"""Compile typed SDK misuse and replay completion metadata without a broker."""
from pathlib import Path
import subprocess
import tempfile

from build import build

if not __debug__:
    raise SystemExit("Run without -O so all assertions execute")

HERE = Path(__file__).resolve().parent

with tempfile.TemporaryDirectory() as tmp:
    project = Path(tmp)
    source = project / "src/main.mb"
    source.parent.mkdir()
    for index, (code, body) in enumerate([
        ("TE002", "web::request(1).load(web::endpoint(1), web::Format::Binary);"),
        ("TE017", "web::request(1).save(web::key(1), 1);"),
        ("BE001", "let s := web::response_stream(1); s.close(); s.close();"),
    ]):
        source.write_text("use web;\nfn main() -> i32 { " + body + " 0 }\n")
        result = subprocess.run(["python3", HERE / "build.py", project, project / f"bad{index}.wasm"],
                                capture_output=True, text=True)
        assert result.returncode and f"error[{code}]" in result.stderr and "main.mb:" in result.stderr, result
    source.write_text("""use web;
fn main() -> i32 {
    let request := web::request(7);
    let result := request.stored(web::Format::Binary);
    if result == web::Reply::Missing {
        if request.socket_read(web::Format::Binary) == web::Reply::WouldBlock { return 5; }
        return -1;
    }
    if result == web::Reply::Denied { return 1; }
    if result == web::Reply::Invalid { return 2; }
    if result == web::Reply::Failed { return 3; }
    if result == web::Reply::Limited { return 4; }
    if result == web::Reply::Unrelated { return 6; }
    if result == web::Reply::Unsupported { return 7; }
    if result == web::Reply::WrongFormat { return 8; }
    if result == web::Reply::Rejected { return 9; }
    if result == web::Reply::Ready { return 0; }
    -1
}
""")
    build(project, project / "typed.wasm")
    subprocess.run(["node", "-e", """
const assert = require("node:assert/strict");
const guest = new WebAssembly.Module(require("node:fs").readFileSync(process.argv[1]));
let id = 7, kind = 2, status = 0, mode = 1;
const wire = {wire_id:()=>id, wire_kind:()=>kind, wire_status:()=>status, wire_mode:()=>mode};
const {main} = new WebAssembly.Instance(guest, {"memobits:custom":wire}).exports;
for(status=0; status<=5; status++) assert.equal(main(),status);
status=0; id=6; assert.equal(main(),6);
id=7; kind=50; assert.equal(main(),7);
kind=2; mode=0; assert.equal(main(),8);
kind=3; assert.equal(main(),9);
status=1; assert.equal(main(),1);
""", project / "typed.wasm"], check=True)
