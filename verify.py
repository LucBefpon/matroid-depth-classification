"""Check the archive, replay the Lean proof and reproduce finite tests."""
from pathlib import Path
import argparse
import graphlib
import hashlib
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
TESTS = ("sparse", "protected", "witness", "lift", "interfaces")


def inventory():
    for entry in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, path = entry.split("  ", 1)
        if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise SystemExit("Checksum mismatch: " + path)
    print("PASS file checksums", flush=True)


def formal():
    files = {file.stem: file for file in LEAN.glob("*.lean")}
    deps = {name: [m for m in re.findall(r"^import (\w+)", path.read_text(), re.M)
                   if m in files] for name, path in files.items()}
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp, LEAN_NUM_THREADS="2")
        def invoke(*cmd):
            p = subprocess.run(cmd, cwd=LEAN, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.returncode:
                raise SystemExit(p.stdout)
            return p.stdout.strip()
        version = invoke("lean", "--version")
        if "version 4.36.0," not in version:
            raise SystemExit("Lean 4.36.0 required. Found " + version)
        for name in graphlib.TopologicalSorter(deps).static_order():
            result = invoke("lean", "-j2", "-DwarningAsError=true",
                            "-o", str(Path(temp) / (name + ".olean")), name + ".lean")
            if name == "Foundations":
                print(result, flush=True)
                for theorem in ('HasTree.restrict', 'HasTree.contract', 'circuit_bound', 'circuit_iff', 'binary_iff'):
                    prefix = "'Depth.Oracle." + theorem + "'"
                    match = re.search(re.escape(prefix) + r" depends on axioms: \[([^\]]*)\]", result)
                    if not match or not {x.strip() for x in match[1].split(",")} <= {
                            "propext", "Classical.choice", "Quot.sound"}:
                        if prefix + " does not depend on any axioms" not in result:
                            raise SystemExit("Check axiom report for " + theorem)
        print("Rebuilt", len(files), "Lean modules", flush=True)
        print(invoke("leanchecker", "--fresh", "-v", "Foundations"), flush=True)
        print("PASS fresh Lean kernel replay", flush=True)


def finite():
    for test in TESTS:
        output = subprocess.check_output([sys.executable, "-IB", "checks/" + test + ".py"], cwd=ROOT)
        expected = (ROOT / "expected" / (test + ".txt")).read_bytes()
        if output != expected:
            raise SystemExit("Output mismatch: " + test)
        print("PASS", test, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--lean-only", action="store_true")
    group.add_argument("--tests-only", action="store_true")
    args = parser.parse_args()
    inventory()
    if not args.tests_only:
        formal()
    if not args.lean_only:
        finite()
