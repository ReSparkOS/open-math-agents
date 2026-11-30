import CornerTradeWindow

/-! The 93-cell window plus one cell in the lower old polygon. The added
triangle occupies half of the rectangle from the earlier deletion. -/
namespace CornerTriangleWindow
open RationalTrapezoidMass MeasureTheory
open private pairCertificate validCertificate massCertificate from CornerTradeWindow

noncomputable section

def recovered : Cell :=
  ⟨1/2,1647028329/3198128704,-97934738/47963977,72958776509/64463585088,-1,821/1344⟩

def cells : List Cell := recovered :: CornerTradeWindow.cells
def witness : Set (ℝ × ℝ) := window cells
def area : ℝ := 28192616629624075113826522816686486745518988598285826606846527430825771277545573341229514318736980799922948316654292274128053546679991729559259508883132246707205945007951/95017929039630305931281805361219466834663248019084063941606773851415539827125782663624500118371328437880813406802757214620445226383377714347512569148576000000000000000000

theorem cell_count : cells.length = 94 := by decide +kernel
theorem recovered_mass : recovered.area = 47963977/409360474112 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem separation_checks :
    CornerTradeWindow.cells.all (fun c => decide (recovered.separated c)) = true := by
  decide +kernel

theorem volume_witness : volume witness = ENNReal.ofReal area := by
  have sep : cells.Pairwise Cell.separated := List.pairwise_cons.mpr
    ⟨fun c hc => of_decide_eq_true ((List.all_eq_true.mp separation_checks) c hc),pairCertificate⟩
  have valid : ∀ c ∈ cells, c.valid := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · decide +kernel
    · exact of_decide_eq_true ((List.all_eq_true.mp validCertificate) c h)
  have exact_mass : mass cells = (28192616629624075113826522816686486745518988598285826606846527430825771277545573341229514318736980799922948316654292274128053546679991729559259508883132246707205945007951/95017929039630305931281805361219466834663248019084063941606773851415539827125782663624500118371328437880813406802757214620445226383377714347512569148576000000000000000000 : ℚ) := by
    change recovered.area + mass CornerTradeWindow.cells = _
    rw [recovered_mass,massCertificate]
    decide +kernel
  rw [witness,volume_window cells valid sep,exact_mass]
  norm_num [area]

theorem measurable_witness : MeasurableSet witness := measurable_window cells

#print axioms recovered_mass
#print axioms volume_witness
end
end CornerTriangleWindow
