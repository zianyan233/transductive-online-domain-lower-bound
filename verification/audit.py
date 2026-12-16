#!/usr/bin/env python3
"""Compare the complete declaration roster with the source digests and reports."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "lean"
RECEIPT = json.loads((ROOT / "verification" / "proof-receipt.json").read_text())
AUTHORIZED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 verification/audit.py [fresh-probe.log]")
    files = {p.stem: p for p in SRC.glob("*.lean")}
    require(set(files) == set(RECEIPT["source_sha256"]), "source roster changed")
    declarations = []
    for name, path in sorted(files.items()):
        b = path.read_bytes()
        require(sha256(b).hexdigest() == RECEIPT["source_sha256"][name],
                f"{name}: the digest differs from the checked source")
        text = b.decode("utf-8")
        forbidden = re.search(
            r"\b(?:sorry|admit|unsafe|run_tac|native_decide|implemented_by)\b"
            r"|^\s*(?:axiom|#eval)\b", text, re.M)
        require(not forbidden, f"{name}: disallowed token")
        declarations.extend("Compressed." + decl for decl in
                            re.findall(r"^theorem\s+(\w+)", text, re.M))
    probes = re.findall(r"^#print axioms\s+(\S+)$",
                        files["Probe"].read_text(encoding="utf-8"), re.M)
    require(len(set(probes)) == 93 and sorted(probes) == sorted(declarations)
            and len(probes) == 93, "the theorem and probe inventories differ")
    log = Path(sys.argv[1]) if len(sys.argv) == 2 else SRC / "build.log"
    seen = {}
    for line in log.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
        clean = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        require(match is not None or clean is not None, "unexpected line: " + line)
        name = (match or clean).group(1)
        terms = {t.strip() for t in match.group(2).split(",")} if match else set()
        require(name not in seen and terms <= AUTHORIZED, "invalid report: " + line)
        seen[name] = terms
    require(set(seen) == set(probes), "not every requested theorem was reported")
    print("PASS: 18 proof modules, 93 theorem reports, standard axioms only")
    print("Compressed.optimum:", ", ".join(sorted(seen["Compressed.optimum"])))


if __name__ == "__main__":
    main()
