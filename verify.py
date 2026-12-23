"""Rebuild the proof and run the artifact checks in an isolated directory.

Default: compile, fresh kernel replay, both C11 programs, Python reference.
Optional --all-kernels: also check the selected export with six checkers.
Optional --proof-only: skip the two C programs and Python tree tests.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-kernels", action="store_true")
    parser.add_argument("--proof-only", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    print("Checking supplied file digests", flush=True)
    for entry in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        want, name = entry.split("  ", 1)
        data = (root / name).read_bytes()
        if name.endswith(".pdf"):
            candidates = (data,)
        else:
            candidates = (data, data.replace(b"\r\n", b"\n"))
        if not any(hashlib.sha256(body).hexdigest() == want for body in candidates):
            sys.exit("File differs from the released artifact: " + name)
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    with TemporaryDirectory(prefix="merkle-check-") as tmp:
        base = Path(tmp)
        for name in ["Merkle.lean","lean-toolchain","verify_export.py"]:
            shutil.copyfile(root / name, base / name)
        env["LEAN_PATH"] = str(base)
        def invoke(cmd):
            print("Running", " ".join(str(a) for a in cmd), flush=True)
            proc = subprocess.run(cmd, cwd=base, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, timeout=1800, text=True,
                                  encoding="utf-8", errors="replace")
            if proc.returncode:
                print(proc.stdout[-4000:])
                sys.exit("Unexpected exit code " + str(proc.returncode))
            return proc.stdout
        def compare(txt, path):
            a = txt.strip().splitlines()
            b = path.read_text(encoding="utf-8-sig").strip().splitlines()
            if a != b:
                print("First lines of actual output:", *a[:3], sep="\n")
                sys.exit("Output differs from " + path.name)
        version = invoke(["lean", "--version"])
        print(version.strip(), flush=True)
        if "4.37.0" not in version:
            sys.exit("The artifact is pinned to Lean 4.37.0.")
        prefix = Path(invoke(["lean","--print-prefix"]).strip())
        def exe(name):
            path = prefix / "bin" / (name + (".exe" if os.name == "nt" else ""))
            return str(path) if path.exists() else name
        output = invoke([exe("lean"),"-DwarningAsError=true","-o","Merkle.olean","Merkle.lean"])
        compare(output,root/"axioms.txt")
        print("Matched", len(output.strip().splitlines()), "axiom reports", flush=True)
        print(invoke([exe("leanchecker"),"--fresh","--verbose","Merkle"]).strip(),flush=True)
        if args.all_kernels:
            print(invoke([sys.executable,"-u","verify_export.py","Merkle.lean"]).strip(),flush=True)
        if not args.proof_only:
            for stem, csv_name in [("traversal","complete.csv"),("packed","packed.csv")]:
                shutil.copyfile(root/(stem+".c"),base/(stem+".c"))
                target = stem + (".exe" if os.name == "nt" else "")
                common = ["-std=c11","-Wall","-Wextra","-Werror","-pedantic","-O2"]
                if os.name == "nt":
                    cc = [exe("leanc"), *common, "-DTINY_CRT"]
                elif shutil.which("cc"):
                    cc = ["cc", *common]
                else:
                    cc = [exe("leanc"), *common, "-DTINY_CRT"]
                invoke(cc + [stem+".c","-o",target])
                txt = invoke([str(base/target)])
                compare(txt,root/csv_name)
                (base/csv_name).write_text(txt,encoding="utf-8")
                print("Matched",csv_name,flush=True)
            shutil.copyfile(root/"crosscheck.py",base/"crosscheck.py")
            compare(invoke([sys.executable,"crosscheck.py"]),root/"digest.csv")
            print("Matched digest.csv",flush=True)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()

