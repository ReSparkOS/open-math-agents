import CornerTriangleWindow
import CornerTriangleTile
import CornerTradeInner

/-! Containment of the 94-cell rational window: the earlier witness uses the
same new sheets, and its added triangle lies in the retained lower old part. -/
namespace CornerTriangleInner
open RationalTrapezoidMass
open CornerTradeGeometry (Pt)
noncomputable section

def trim : ℝ := 1 / 1000000000
abbrev patch := CornerTriangleTile.scorePatch trim trim
abbrev finiteTile := CornerTriangleTile.tile trim trim patch

theorem recovered_old {ε : ℝ} {p : Pt} (hp : CornerTriangleWindow.recovered.contains p) :
    CornerTriangleGeometry.P ε p := by
  rcases hp with ⟨⟨hx,hX⟩,hy,hY⟩
  norm_num [CornerTriangleWindow.recovered] at hx hX hy hY
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,Or.inl ⟨?_,?_,?_⟩⟩,Or.inr ?_⟩
  all_goals first | linarith | (unfold CornerTriangleGeometry.g CornerTradeGeometry.u; linarith)

theorem witness_subset : CornerTriangleWindow.witness ⊆ {p : Pt | finiteTile p} := by
  intro p hp
  obtain ⟨c,hc,hp⟩ := mem_window_iff.mp hp
  rcases List.mem_cons.mp hc with hnew | hprev
  · subst c
    exact Or.inl (recovered_old hp)
  · have prev := CornerTradeInner.witness_subset (mem_window_iff.mpr ⟨c,hprev,hp⟩)
    change CornerTradeGeometry.P trim p ∨ _ at prev
    rcases prev with old | present
    · exact Or.inl (CornerTriangleGeometry.rectangle_subset (by norm_num [trim]) old)
    · exact Or.inr present

#print axioms recovered_old
#print axioms witness_subset
end
end CornerTriangleInner
