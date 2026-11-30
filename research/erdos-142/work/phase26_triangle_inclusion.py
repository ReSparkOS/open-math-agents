"""Generate exact containment lemmas for the oblique, positively trimmed tile."""
from phase23_piecewise_inclusion import source
import phase26_triangle_witness as witness


def triangle_source():
    proof = source(witness).replace('CornerTrade', 'CornerOptimal')
    lower = '    · left; dsimp [CornerOptimalGeometry.u]; linarith\n'
    upper = '    · right; linarith\n'
    lower_count = sum(1 for role, _ in witness.parts() if role[0:2] == ('old', 0))
    upper_count = sum(1 for role, _ in witness.parts() if role[0] == 'old' and role[1] != 0)
    assert proof.count(lower) == lower_count and proof.count(upper) == upper_count
    return proof.replace(upper, '    · left; linarith\n').replace(
        lower, '    · right; dsimp [CornerOptimalGeometry.u,CornerOptimalGeometry.g]; linarith\n'
    )


if __name__ == '__main__':
    (witness.OUT/'CornerOptimalInner.lean').write_text(triangle_source(), encoding='utf-8')
