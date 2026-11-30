"""Build only the headline's transitive project sources, from a clean directory."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys

source, build, lean = (Path(arg).resolve() for arg in sys.argv[1:4])
dependencies = sys.argv[4]
stage = build / "src"
stage.mkdir()
environment = dict(os.environ, LEAN_PATH=f"{build}:{dependencies}")
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
headline = "ShiftedCutHeadline"
compiled = {}
axiom_reports = {}


def source_code(text):
    """Remove strings and nested Lean comments while preserving token boundaries."""
    token = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.DOTALL)
    depth, position, parts = 0, 0, []
    while position < len(text):
        if depth:
            opening, closing = text.find("/-", position), text.find("-/", position)
            if closing < 0:
                raise ValueError("unclosed Lean block comment")
            if 0 <= opening < closing:
                position, depth = opening + 2, depth + 1
            else:
                position, depth = closing + 2, depth - 1
            continue
        match = token.search(text, position)
        if match is None:
            parts.append(text[position:])
            break
        parts.extend((text[position:match.start()], " "))
        position = match.end()
        if match.group() == "/-":
            depth = 1
    return "".join(parts)


def closure(roots):
    graph, files = {}, {}

    def visit(module, ancestors):
        if module in ancestors:
            raise ValueError(f"cyclic project import at {module}")
        if module in graph:
            return
        file = source / f"{module}.lean"
        data = file.read_bytes()
        code = source_code(data.decode("utf-8-sig"))
        bad = re.search(r"\b(?:sorry|admit|axiom)\b", code)
        if bad:
            raise ValueError(f"{module} contains forbidden token {bad.group()}")
        imports = re.findall(r"(?m)^\s*(?:public\s+)?import[ \t]+([^\n]+)", code)
        local = []
        for line in imports:
            for name in line.split():
                if name == "Mathlib" or name.startswith("Mathlib."):
                    continue
                if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", name):
                    raise ValueError(f"{module} imports unsupported module {name}")
                if not (source / f"{name}.lean").is_file():
                    raise ValueError(f"{module} has missing source import {name}")
                local.append(name)
                visit(name, ancestors | {module})
        graph[module] = local
        files[module] = data

    for root in roots:
        visit(root, set())
    return graph, files


def audit_axioms(module, output):
    if re.search(r"\b(?:sorryAx|sorry|admit)\b", output):
        raise ValueError(f"{module}: compiler reported a placeholder")
    reports = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        axioms = set(filter(None, map(str.strip, values.split(","))))
        if not axioms <= allowed_axioms:
            raise ValueError(f"unexpected axioms of {name}: {axioms - allowed_axioms}")
        reports[name] = axioms
    return reports


def compile_module(module, data):
    (stage / f"{module}.lean").write_bytes(data)
    result = subprocess.run([lean, "-j1", "-o", build / f"{module}.olean", f"{module}.lean"],
                            cwd=stage, env=environment, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    (build / f"{module}.log").write_text(result.stdout)
    if result.returncode:
        print(result.stdout, flush=True)
        raise RuntimeError(f"kernel build failed at {module}")
    return audit_axioms(module, result.stdout)


def build_roots(roots):
    graph, files = closure(roots)
    fingerprints = {}
    # closure lists dependencies before the modules which import them.
    for module, parents in graph.items():
        digest = sha256(files[module])
        for parent in parents:
            digest.update(fingerprints[parent].encode())
        fingerprints[module] = digest.hexdigest()
    remaining = {m for m in graph if compiled.get(m) != fingerprints[m]}
    with ThreadPoolExecutor(max_workers=int(os.environ.get("JOBS", "3"))) as pool:
        while remaining:
            ready = sorted(m for m in remaining if not remaining.intersection(graph[m]))
            if not ready:
                raise ValueError("no buildable node")
            running = {pool.submit(compile_module, m, files[m]): m for m in ready}
            for future in as_completed(running):
                m = running[future]
                axiom_reports[m] = future.result()
                compiled[m] = fingerprints[m]
                remaining.remove(m)
                print(f"checked {m}  sha256 {sha256(files[m]).hexdigest()}", flush=True)
    if any((source / f"{m}.lean").read_bytes() != data for m, data in files.items()):
        raise ValueError("a project source changed during the build; rerun the audit")
    return graph


if __name__ == "__main__":
    graph = build_roots([headline])
    if set(compiled) != set(graph):
        raise ValueError("extraneous local modules outside the final import closure")
    expected_names = {"ShiftedCutHeadline.shifted_cut_integer_bound",
                      "ShiftedCutHeadline.explicit_integer_lower_bound"}
    if set(axiom_reports[headline]) != expected_names:
        raise ValueError("missing headline axiom report")
    for name, axioms in axiom_reports[headline].items():
        print(f"headline theorem {name}: {', '.join(sorted(axioms))}")
    print(f"Clean transitive closure: {len(graph)} source modules; "
          f"{sum(map(len, axiom_reports.values()))} printed axiom checks.")
    scope = Path(__file__).with_name("phase19_audit_claim.lean").read_bytes()
    reports = compile_module("ShiftedCutAudit", scope)
    expected_scope = {"ShiftedCutAudit.exact_claim", "ShiftedCutAudit.explicit_claim",
                      "ShiftedCutAudit.explicit_sets", "ShiftedCutAudit.explicit_sets_one_to_N"}
    if set(reports) != expected_scope:
        raise ValueError("missing independent type or extremal-set check")
    for name, axioms in reports.items():
        print(f"scope theorem {name}: {', '.join(sorted(axioms))}")
    print("Scope verified: every positive asymptotic error; unconditional rounded constant; "
          "actual subsets of both {0,...,N-1} and {1,...,N} satisfying the ordinary midpoint equation.")
