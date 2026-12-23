"""Check the dependency closure of all #print axioms targets.

Usage: python verify_export.py [path/to/Merkle.lean]
Requires compiled Merkle.olean, the Lean 4.37.0 distribution and Python 3.10+.
Source proof is data to the checkers. The only files made by this script
are in an automatically managed temporary directory.
"""
import json
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def main():
    lean = Path(sys.argv[1] if len(sys.argv) > 1 else "Merkle.lean").resolve()
    if not lean.with_suffix(".olean").is_file():
        sys.exit("Compile Merkle.lean into Merkle.olean first.")
    targets = re.findall(r"^#print axioms ([a-zA-Z0-9_.]+)$",
                         lean.read_text(encoding="utf-8-sig"), flags=re.MULTILINE)
    if not targets or len(set(targets)) != len(targets):
        sys.exit("Bad list of root declarations.")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(lean.parent)
    env["LEAN_ABORT_ON_PANIC"] = "1"
    env["LEAN_NUM_THREADS"] = "4"
    def run(args, **kwargs):
        return subprocess.run(args, cwd=lean.parent, env=env,
                              stdin=subprocess.DEVNULL, timeout=900, **kwargs)
    prefix = Path(run(["lean","--print-prefix"], check=True,
                      capture_output=True, text=True).stdout.strip())
    def binary(n):
        exe = prefix / "bin" / (n + (".exe" if os.name == "nt" else ""))
        return str(exe) if exe.exists() else (shutil.which(n) or n)
    print(run([binary("lean"), "--version"], check=True, capture_output=True,
              text=True).stdout.strip(), flush=True)
    print("Targets:", len(targets), flush=True)
    print("Lean source SHA-256:", hashlib.sha256(lean.read_bytes()).hexdigest(), flush=True)
    allowed = ["propext","Classical.choice","Quot.sound"]
    with tempfile.TemporaryDirectory() as tmp:
        exp = Path(tmp) / "selected.ndjson"
        config = Path(tmp) / "nanoda.json"
        with exp.open("wb") as stream:
            run([binary('leanexport'), "Merkle", "--", *targets], stdout=stream, check=True)
        names = {0: ""}
        checked = set()
        axioms = []
        with exp.open(encoding="utf-8") as fd:
            for line in fd:
                part = json.loads(line)
                if "in" in part and "str" in part:
                    a = part["str"]
                    names[part["in"]] = (names[a["pre"]] + "." + a["str"]).lstrip(".")
                if "in" in part and "num" in part:
                    a = part["num"]
                    names[part["in"]] = (names[a["pre"]] + "." + str(a["i"])).lstrip(".")
                for t in ("thm","def","axiom","opaque"):
                    if t in part and "name" in part[t]:
                        name = names[part[t]["name"]]
                        if name in targets:
                            checked.add(name)
                        if t == "axiom":
                            axioms.append(name)
        if sorted(axioms) != sorted(allowed) or len(checked) != len(targets):
            raise RuntimeError((axioms, "missing", sorted(set(targets) - checked)))
        print("All target names present. Axioms:", ", ".join(sorted(axioms)), flush=True)
        config.write_text(json.dumps({
            "use_stdin": False, "export_file_path": str(exp),
            "permitted_axioms": allowed, "unpermitted_axiom_hard_error": True,
            "num_threads": 4, "nat_extension": True, "string_extension": True
        }), encoding="utf-8")
        commands = [
            ("leanchecker", "--from-export", exp),
            ("leanchecker-paranoid", "--from-export", exp),
            ("lean4lean", "--import", exp),
            ("nanoda_bin", config),
            ("con-leche", exp),
            ("con-ron", exp),
        ]
        failures = []
        for name, *args in commands:
            print("Running",name,flush=True)
            try:
                proc = run([binary(name), *args],capture_output=True)
                print(name, "exit", proc.returncode, flush=True)
                if proc.returncode:
                    failures.append(name)
                    print((proc.stdout + proc.stderr).decode("utf-8", "replace")[-1700:])
            except (FileNotFoundError,subprocess.TimeoutExpired) as exc:
                print(str(exc))
                failures.append(name)
        if failures:
            sys.exit("Failed: "+", ".join(failures))
        print("All six checks accepted the selected export.")


if __name__ == "__main__":
    main()

