"""Compile publication modules and a manuscript in a temporary workspace.

Call from the individual paper's verify.py with Python assertions enabled.
The per-paper checks select the statements and inspect the PDF text.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def run(args, dest, env=None):
    proc = subprocess.run(args, cwd=dest, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if proc.returncode:
        raise RuntimeError(proc.stdout[-2400:])
    return proc.stdout


def formal(dest, modules, record):
    from check import L, env
    version = run([L, "--version"], dest).strip()
    assert "4.12.0," in version
    record(version)
    tool_env = env(dest)
    for module, names in modules.items():
        path = ROOT/"outputs"/(module+".lean")
        assert not re.search(r"\b(sorry|admit|native_decide|unsafe|axiom)\b",
                             path.read_text(encoding="utf8"))
        result = run([L, "--root="+str(path.parent), "-o", dest/(module+".olean"), path],
                     dest, tool_env)
        assert "sorryAx" not in result
        probe = dest/"Probe.lean"
        probe.write_text(f"import {module}\n" + "".join(
            f"#check {name}\n#print axioms {name}\n" for name in names), encoding="utf8")
        results = run([L, probe], dest, tool_env)
        assert names and all(name in results for name in names) and "sorryAx" not in results
        reports = re.findall(
            r"^'([^'\r\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|"
            r"does not depend on any axioms)\s*$", results, flags=re.M)
        assert [key for key, _ in reports] == names, (reports, names)
        for key, axioms in reports:
            assert (not axioms or set(re.split(r",\s*", axioms)) <=
                    {"Quot.sound", "Classical.choice", "propext"}), (key, axioms)
        record(f"Fresh build of outputs/{path.name} and import from temporary directory.")
        record(results.strip())


def manuscript(dest, here, check_pages, record):
    src = here/(here.name+".tex")
    cmd = ["pdflatex", "-halt-on-error", "-interaction=nonstopmode", "-file-line-error", src]
    version = run(["pdflatex", "--version"], dest).splitlines()[0]
    if "MiKTeX" in version:
        cmd.insert(1, "--disable-installer")
    for _ in range(2):
        run(cmd, dest)
    data = (dest/(src.stem+".log")).read_text(encoding="utf8", errors="replace")
    problems = [line for line in data.splitlines() if re.search(
        r"Warning|Overfull|Underfull|Missing character|undefined references|duplicate ignored", line)]
    assert not problems, problems
    out = dest/(src.stem+".pdf")
    info = run(["pdfinfo", out], dest)
    assert re.search(r"Page size:\s+612 x 792 pts", info)
    assert re.search(r"^Author:[ \t]*Jiachen Ren[ \t]*$", info, re.M)
    pages = run(["pdftotext", "-layout", out, "-"], dest).strip().split("\f")
    assert len(pages) >= 3 and all(p.strip() for p in pages)
    first = " ".join(pages[0].split())
    assert all(s in first for s in ("Jiachen Ren", "Southwest Petroleum University, China",
                                     "0009-0003-6606-5413"))
    assert re.search(r"AI (?:tools )?assisted", " ".join(" ".join(pages).split()))
    assert "Abstract" in pages[0] and "References" in pages[-1] and "??" not in "".join(pages)
    check_pages(pages)
    record(version + ", two passes, no TeX warnings or box diagnostics.")
    record(f"{len(pages)} letter pages. Author metadata, byline, affiliation, ORCID, AI disclosure, title/abstract, main results and references checked.")
    target = ROOT/"output/pdf"/out.name
    target.parent.mkdir(exist_ok=True, parents=True)
    if target.exists():
        # Keep a byte-identical artifact in Git if only TeX's clock or PDF ID changed.
        def stable(data):
            return re.sub(rb"/ID\s*\[\s*<[0-9a-fA-F]+>\s*<[0-9a-fA-F]+>\s*\]", b"/ID",
                          re.sub(rb"/(?:CreationDate|ModDate)\s*\(D:[^)]*\)", b"/DATE", data))
        if stable(target.read_bytes()) == stable(out.read_bytes()):
            return
    shutil.copyfile(out, target)


def rebuild(here, modules, check_pages, record, *, after_formal=None):
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    tmp = ROOT/"tmp/pdfs"
    tmp.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=tmp, prefix="paper-") as workdir:
        formal(Path(workdir), modules, record)
        if after_formal is not None:
            after_formal(Path(workdir), record)
        manuscript(Path(workdir), here, check_pages, record)
