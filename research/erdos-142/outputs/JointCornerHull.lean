import JointCornerFrame
import JointCornerCells

/-! The inherited ridge lies in the nine rational support cells. -/
namespace JointCornerGeometry
open JointCornerFrame
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open JointCornerBase (params)
open JointCornerCells (OldHull)
noncomputable section

set_option maxHeartbeats 4000000 in
theorem old_covered {p : Pt} (hp : Old p) : ∃ i : Fin 9, OldHull i p := by
  obtain ⟨orig,cut,notch⟩ := hp
  rcases orig with h | ⟨w,i,j,hw,rfl⟩
  · obtain ⟨⟨x,X,y,Y⟩,cap,h⟩ := h
    rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c⟩ | ⟨a,b,c,d⟩
    · use 0
      dsimp [OldHull,params] at *
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
    · use 1
      dsimp [OldHull,params] at *
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
    · use 2
      dsimp [OldHull,params] at *
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
  · obtain ⟨strip,tag⟩ := hw
    have lowzero := zero_level_min strip
    obtain ⟨⟨x,Xw,y,Y⟩,nlo,nhi,ab,shoulder⟩ := strip
    rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,sc⟩
    · by_cases h : params.n w<params.h
      · use 3
        try simp only [Int.cast_zero,Int.cast_one] at *
        dsimp [OldHull,lift,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
          JointRidgeParameters.Data.H,JointRidgeParameters.Data.V,JointRidgeParameters.Data.h,params] at *
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
      · rcases shoulder with no | sl
        · exact (h no).elim
        use 4
        try simp only [Int.cast_zero,Int.cast_one] at *
        dsimp [OldHull,lift,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
          JointRidgeParameters.Data.H,JointRidgeParameters.Data.V,JointRidgeParameters.Data.h,
          JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,params] at *
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
    · by_cases h : params.n w<params.h
      · use 5
        dsimp [lift] at notch
        push_cast at notch
        rcases notch with no | no | kept <;>
          try simp only [Int.cast_zero,Int.cast_one] at *
        all_goals dsimp [OldHull,lift,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
          JointRidgeParameters.Data.H,JointRidgeParameters.Data.V,JointRidgeParameters.Data.h,params] at *
        all_goals refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
      · rcases shoulder with no | sl
        · exact (h no).elim
        use 6
        try simp only [Int.cast_zero,Int.cast_one] at *
        dsimp [OldHull,lift,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
          JointRidgeParameters.Data.H,JointRidgeParameters.Data.V,JointRidgeParameters.Data.h,
          JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,params] at *
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
    · have zs := lowzero sc
      have xc : X+D < (lift w 0 0).1 := by
        rcases cut with c | c | c
        · dsimp [lift] at c; push_cast at c; linarith
        · dsimp [lift] at c; push_cast at c; linarith
        · exact c
      by_cases h : params.n w<params.h
      · use 7
        try simp only [Int.cast_zero,Int.cast_one] at *
        dsimp [OldHull,lift,X,D,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
          JointRidgeParameters.Data.H,JointRidgeParameters.Data.V,JointRidgeParameters.Data.h,params] at *
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
      · rcases shoulder with no | sl
        · exact (h no).elim
        use 8
        try simp only [Int.cast_zero,Int.cast_one] at *
        dsimp [OldHull,lift,X,D,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
          JointRidgeParameters.Data.H,JointRidgeParameters.Data.V,JointRidgeParameters.Data.h,
          JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,params] at *
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith

#print axioms old_covered
end
end JointCornerGeometry

