"""Build and replay the A355008 proofs in a temporary Lean search path."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
EXPECTED = ('stable', 'missing', 'sim_ok', 'certificate', 'masks', 'gap765', 'eventually_absent', 'no_partition', 'disjoint', 'exclusion', 'preserve', 'infinite_gaps', 'unbounded', 'finite_check', 'minimal', 'unique_entry', 'columns', 'absent_from_columns')
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, env=None):
    p = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf8")
    if p.returncode:
        raise RuntimeError(p.stdout or f"{cmd[0]} exited with {p.returncode}")
    return p.stdout.strip()


def verify():
    source = (ROOT / "Sigrist.lean").read_bytes()
    if re.search(rb"\b(sorry|admit|axiom|native_decide)\b", source):
        raise RuntimeError("Prohibited token in the Lean source")
    version = run("lean", "--version")
    prefix = Path(run("lean", "--print-prefix"))
    checker = prefix / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        env = {**os.environ, "LEAN_PATH": tmp}
        output = run("lean", "-DwarningAsError=true", "-o",
                     str(Path(tmp) / "Sigrist.olean"), "Sigrist.lean", env=env)
        reports = re.findall(r"'Sigrist\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        if tuple(name for name, _ in reports) != EXPECTED:
            raise RuntimeError("Missing or unexpected axiom reports\n" + output)
        for name, axioms in reports:
            if axioms and set(axioms.split(", ")) - ALLOWED:
                raise RuntimeError(f"Unexpected axiom in {name} ({axioms})")
        replay = run(str(checker), "--verbose", "Sigrist", env=env)
        if "replaying Sigrist" not in replay:
            raise RuntimeError("Missing replay confirmation\n" + replay)
    if source != (ROOT / "Sigrist.lean").read_bytes():
        raise RuntimeError("Lean source changed during verification")
    report = "\n".join([version, "Sigrist.lean SHA256 " + hashlib.sha256(source).hexdigest(),
                        output, replay, "Lean and leanchecker exited with code 0."])
    (ROOT / "lean-check.txt").write_text(report + "\n", encoding="utf8")
    print(report)


if __name__ == "__main__":
    verify()
