"""Split the generated trapezoid inclusion proof into short Lean modules."""
import re


def generate_blocks(window, proof, destination, size=24):
    literal = window.split("def cells : List Cell := [\n", 1)[1].split("]", 1)[0]
    cells = [s.strip().rstrip(",") for s in literal.splitlines() if s.strip()]
    start = proof.split("  all_goals rcases h", 1)[1].split("\n  · ", 1)
    common = "  all_goals rcases h" + start[0] + "\n"
    each = ("  · " + start[1]).split("\n#print axioms", 1)[0]
    cases = re.split(r"(?=^  · )", each, flags=re.M)
    cases = [s for s in cases if s.strip()]
    assert len(cases) == len(cells)
    header = proof.split("namespace RidgeFootprintFine", 1)[0]
    block_count = 0
    for i in range(0, len(cells), size):
        k = block_count
        block_count += 1
        chunk = cells[i:i+size]
        lines = [header, "namespace RidgeAreaFineBlocks", "open RationalTrapezoidMass RefinedRowGeometry RidgeAreaFineModel",
                 "noncomputable section", f"def block{k} : List Cell := [",
                 ",\n".join(chunk) + "]", "set_option maxRecDepth 10000", "set_option maxHeartbeats 5000000 in",
                 f"theorem include{k} {{p : Pt}} {{c : Cell}} (hc : c ∈ block{k}) (h : c.contains p) : finiteTile p := by",
                 f"  simp only [block{k},List.mem_cons,List.not_mem_nil,or_false] at hc",
                 "  rcases hc with " + "|".join(["rfl"]*len(chunk)), common.rstrip(),
                 "".join(cases[i:i+size]), "end", "end RidgeAreaFineBlocks", ""]
        (destination / f"RidgeAreaFineBlock{k}.lean").write_text("\n".join(lines), encoding="utf8", newline="\n")
    modnames = [f"RidgeAreaFineBlock{k}" for k in range(block_count)]
    blocks = [f"block{k}" for k in range(block_count)]
    lines = [*(f"import {m}" for m in modnames), "namespace RidgeFootprintFine",
             "open RidgeAreaFineBlocks RationalTrapezoidMass RefinedRowGeometry RidgeAreaFineModel",
             "noncomputable section", "set_option maxRecDepth 10000", "set_option maxHeartbeats 5000000 in",
             "theorem witness_subset : RidgeAreaFineWindow.witness ⊆ {p : Pt | finiteTile p} := by",
             "  intro p hp", "  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp",
             "  change c ∈ ("+" ++ ".join(blocks)+") at hc", "  simp only [List.mem_append] at hc",
             "  repeat' first", *(f"    | exact include{k} hc h" for k in range(block_count)),
             "    | rcases hc with hc | hc",
             "#print axioms witness_subset", "end", "end RidgeFootprintFine", ""]
    return "\n".join(lines)
