import HorizonSeamFloors
import HorizonCornerHull

namespace HorizonSeamSupport
open RefinedRowGeometry (Pt lift)
noncomputable section
set_option maxHeartbeats 3000000

theorem covered {p : Pt} (hp : p∈HorizonCornerMass.witness) :
    ∃ i, Cell i p := by
  rcases hp with h|h
  · obtain ⟨i,hi⟩ := HorizonCornerGeometry.old_covered (HorizonCornerMass.old_mem h)
    have low := low_or h
    fin_cases i
    · refine ⟨0,?_⟩
      change HorizonCornerCells.OldHull 0 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F]
    · refine ⟨1,?_⟩
      change HorizonCornerCells.OldHull 1 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F]
    · refine ⟨2,?_⟩
      change HorizonCornerCells.OldHull 2 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F]
    · refine ⟨3,?_⟩
      change HorizonCornerCells.OldHull 3 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F]
    · refine ⟨4,?_⟩
      change HorizonCornerCells.OldHull 4 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F]
    · refine ⟨5,?_⟩
      change HorizonCornerCells.OldHull 5 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F]
    · refine ⟨6,?_⟩
      change HorizonCornerCells.OldHull 6 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F]
    · refine ⟨7,?_⟩
      change HorizonCornerCells.OldHull 7 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      have q : (41/50:ℝ)<p.1+p.2 := by rcases low with a|a|a <;> linarith only [a,X,Y]
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,q]
    · refine ⟨8,?_⟩
      change HorizonCornerCells.OldHull 8 p at hi
      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩
      have q : (41/50:ℝ)<p.1+p.2 := by rcases low with a|a|a <;> linarith only [a,X,Y]
      dsimp [Cell]; repeat' apply And.intro
      all_goals linarith only [x,X,y,Y,z,Z,f,F,q]

  · obtain ⟨w,i,j,ht,tg,rfl⟩ := HorizonCornerFrame.patch_of_raw (HorizonCornerMass.new_mem h)
    obtain ⟨hu,wx,wy,wl,wr⟩ := ht
    rcases tg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨9,?_⟩
      dsimp [HorizonCornerFrame.A,HorizonCornerFrame.η,HorizonCornerFrame.cap,HorizonCornerFrame.level,HorizonCornerFrame.D] at wx wy wl wr
      norm_num [Cell,lift]
      repeat' apply And.intro
      all_goals linarith only [wx,wy,wl,wr]
    · refine ⟨10,?_⟩
      dsimp [HorizonCornerFrame.A,HorizonCornerFrame.η,HorizonCornerFrame.cap,HorizonCornerFrame.level,HorizonCornerFrame.D] at wx wy wl wr
      norm_num [Cell,lift]
      repeat' apply And.intro
      all_goals linarith only [wx,wy,wl,wr]
    · refine ⟨11,?_⟩
      dsimp [HorizonCornerFrame.A,HorizonCornerFrame.η,HorizonCornerFrame.cap,HorizonCornerFrame.level,HorizonCornerFrame.D] at wx wy wl wr
      norm_num [Cell,lift]
      repeat' apply And.intro
      all_goals linarith only [wx,wy,wl,wr]

#print axioms covered
end
end HorizonSeamSupport
