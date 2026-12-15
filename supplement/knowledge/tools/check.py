from pathlib import Path
import os
ROOT = Path(__file__).resolve().parents[2]
L = Path(os.environ.get("LEAN", "lean"))
lake = Path(os.environ.get("MATHLIB", ROOT / "work/m")).resolve() / ".lake"

def env(dest):
    paths = [dest, lake/"build/lib"]
    paths += [p/".lake/build/lib" for p in sorted((lake/"packages").iterdir()) if p.is_dir()]
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
