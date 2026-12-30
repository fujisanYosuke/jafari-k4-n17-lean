"""Audit the project's Lean proofs. Run from any directory with python3 verify.py."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / ".lake"
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|"
    r"ofReduceBool|ofReduceNat|trustCompiler|addDeclWithoutChecking)\b"
)


def without_comments(text):
    """Keep line numbers and token boundaries, including in nested Lean comments."""
    outside = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
    inside = re.compile(r"/-|-/")
    parts = []
    start = depth = 0
    while match := (inside if depth else outside).search(text, start):
        chunk = text[start:match.start()]
        parts.append("\n" * chunk.count("\n") if depth else chunk)
        token = match.group()
        if token == "/-":
            depth += 1
        elif token == "-/":
            depth -= 1
        parts.append(" " + "\n" * token.count("\n"))
        start = match.end()
    if depth:
        raise ValueError("unclosed Lean comment")
    return "".join(parts) + text[start:]


def check_source(path):
    source = without_comments(path.read_text(encoding="utf-8"))
    match = FORBIDDEN.search(source)
    if match:
        line = source.count("\n", 0, match.start()) + 1
        raise ValueError(f"{path.name}:{line}: forbidden {match.group()}")
    return source


def check_target(source):
    # Specs/Targets.lean holds a statement without a proof, not a Lean module.
    lock = without_comments((ROOT / "Specs/Targets.lean").read_text(encoding="utf-8"))
    lock = lock[lock.index("theorem "):].strip()
    name = lock.split()[1]
    statement = source[source.index("theorem " + name):].split(":= by", 1)[0]
    if lock.split() != statement.split():
        raise ValueError(f"target statement changed: {name}")


def run(*args, log):
    result = subprocess.run(args, cwd=ROOT, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (LOGS / log).write_text(result.stdout, encoding="utf-8")
    if result.returncode or "declaration uses 'sorry'" in result.stdout:
        print(result.stdout[-2000:], file=sys.stderr)
        raise ValueError(f"{' '.join(args)} failed; see {LOGS / log}")
    return result.stdout


def main():
    if (ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.19.0":
        raise ValueError("unexpected lean-toolchain")
    check_target(check_source(ROOT / "Jafari.lean"))
    modules = {"Jafari"}
    for path in sorted(ROOT.glob("SsAux*.lean")):
        check_source(path)
        modules.add(path.stem)
    check_source(ROOT / "Specs/Audit.lean")

    # Build before importing the proofs. Keep logs out of the tracked snapshots.
    LOGS.mkdir(exist_ok=True)
    run("lake", "build", log="build-verification.txt")
    audit = run("lake", "env", "lean", "Specs/Audit.lean", log="verification.txt")
    counts = dict(re.findall(r"^audited (\w+) (\d+)$", audit, re.MULTILINE))
    if modules != counts.keys():
        raise ValueError(f"source/audit module mismatch: {sorted(modules ^ counts.keys())}")
    print(audit.strip())
    print(f"PASS: {len(counts)} modules, {sum(map(int, counts.values()))} theorem declarations "
          "(including generated proofs); target statements match")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"FAIL: {exc}")
