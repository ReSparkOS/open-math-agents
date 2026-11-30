"""Generate the lower-corner inner-window inclusion certificate."""
from phase23_piecewise_inclusion import source
import phase25_corner_witness

if __name__=="__main__":
    target=phase25_corner_witness.OUT/"CornerTradeInner.lean"
    target.write_text(source(phase25_corner_witness),encoding="utf-8")

