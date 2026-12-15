#!/usr/bin/env python3
"""Serialize Lean commands and print portable, auditable logs."""
import fcntl
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LOCK = Path("/tmp/math-sprint-lean-build.lock")
commands = [["lake", "build"], ["lake", "env", "lean", "Audit.lean"]]
if len(sys.argv) > 1:
    commands = [sys.argv[1:]]
with LOCK.open("a") as lock:
    fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
    for argv in commands:
        print("+ " + " ".join(argv), flush=True)
        result = subprocess.run(argv, cwd=HERE, capture_output=True, text=True)
        for payload in (result.stdout, result.stderr):
            print(payload.replace(str(HERE) + "/", ""), end="", flush=True)
        print(f"exit={result.returncode}", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
