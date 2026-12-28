"""Share stock.mb without allowing source links through the Web builder."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BUILDER = HERE.parents[1] / "web/platform/build.py"
with tempfile.TemporaryDirectory() as tmp:
    project = Path(tmp)
    (project / "src").mkdir()
    for source in [HERE / "src/main.mb", HERE.parent / "inventory/src/stock.mb"]:
        shutil.copyfile(source, project / "src" / source.name)
    shutil.copyfile(HERE / "policy.json", project / "policy.json")
    subprocess.run([sys.executable, BUILDER, project, sys.argv[1]], check=True)
