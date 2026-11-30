"""Rebuild the ordinary-integer result from its local source closure and pinned Mathlib.

Run with the directory of the Mathlib checkout (or a Lake project that depends on it).
The optional second argument is the directory containing the research Lean files.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
HEADLINE = "RidgePoleTradeHeadline"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def closure(source):
    deps = {}
    todo = [HEADLINE]
    while todo:
        name = todo.pop()
        if name in deps:
            continue
        body = (source / (name+".lean")).read_text(encoding="utf-8-sig")
        imports = re.findall(r"^(?:(?:private|public) )?import ([\w. ]+)", body, re.M)
        deps[name] = {item for line in imports for item in line.split()
                      if item != "Mathlib" and not item.startswith("Mathlib.")}
        todo.extend(deps[name])
    return deps

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("source", nargs="?", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    project = args.project.resolve()
    source = args.source.resolve()
    package = project / ".lake" / "packages" / "mathlib"
    if not package.is_dir():
        package = project
    def read(cmd, cwd):
        return subprocess.check_output(cmd, cwd=cwd, text=True).strip()
    if read(["git", "rev-parse", "HEAD"], package) != PIN:
        raise ValueError("The Mathlib checkout has a different revision")
    lean = read(["lake", "env", "which", "lean"], project)
    version = read([lean, "--version"], project)
    if "version 4.33.1," not in version:
        raise ValueError(version)
    paths = [str((project / p).resolve()) for p in
             read(["lake", "env", "printenv", "LEAN_PATH"], project).split(os.pathsep) if p]
    deps = closure(source)
    with tempfile.TemporaryDirectory(prefix="ridge-effective-") as tmp:
        dest = Path(tmp)
        for name in deps:
            shutil.copyfile(source / (name+".lean"), dest / (name+".lean"))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]))
        def build(name):
            result = subprocess.run([lean, "-j1", "-o", name+".olean", name+".lean"], cwd=dest,
                                    env=env, capture_output=True, text=True)
            log = result.stdout+result.stderr
            if result.returncode or "sorryAx" in log or "declaration uses 'sorry'" in log:
                raise RuntimeError(name+"\n"+log)
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", log)
            for declaration, axioms in reports:
                if not set(axioms.split(", ")).issubset(AXIOMS):
                    raise ValueError((declaration, axioms))
            if name == HEADLINE:
                for theorem in ["effective_roth", "benchmark_comparison"]:
                    if not any(d == "RidgePoleTrade."+theorem for d, _ in reports):
                        raise ValueError("Missing axiom report for "+theorem)
            return len(reports)
        done, running = set(), {}
        count = 0
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while len(done) < len(deps):
                for name, requirements in deps.items():
                    if len(running) >= args.jobs:
                        break
                    if name not in done and name not in running.values() and requirements <= done:
                        running[pool.submit(build, name)] = name
                if not running:
                    raise ValueError("Dependency cycle")
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for job in finished:
                    count += job.result()
                    name = running.pop(job)
                    done.add(name)
                    print(f"[{len(done)}/{len(deps)}] {name}", flush=True)
        print(f"{version}\nMathlib {PIN}\n{count} axiom reports, all standard", flush=True)

if __name__ == "__main__":
    main()
