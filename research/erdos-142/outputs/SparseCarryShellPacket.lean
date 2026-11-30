import Mathlib.Tactic

/-! Four radix-carry events can remain invisible to both digit checksums.
The exact core identities and a complete 30-coordinate example are verified. -/
namespace SparseCarryShellPacket

def value (q : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => x*q^xs.length+value q xs
def digitSum (xs : List ℤ) := xs.sum
def energy (xs : List ℤ) := (xs.map fun x => x^2).sum
def highCount (q : ℤ) (xs : List ℤ) := (xs.filter fun x => q≤2*x).length
def distance (xs ys : List ℤ) := ((xs.zip ys).filter fun p => p.1≠p.2).length

def X (q : ℤ) := [0,q-2,1,0,q-1,1,q-2,q-1]
def Y (q : ℤ) := [0,q-1,0,q-1,q-1,0,q-1,0]
def Z (q : ℤ) := [1,0,0,q-2,q-2,q-1,q-1,1]

theorem prefix_identities (q : ℤ) :
    value q (X q)+value q (Z q)=2*value q (Y q) ∧
    digitSum (X q)=digitSum (Y q) ∧ digitSum (Z q)=digitSum (Y q) ∧
    energy (X q)=energy (Y q)-(4*q-8) ∧ energy (Z q)=energy (Y q)-(4*q-8) := by
  simp [X,Y,Z,value,digitSum,energy]
  repeat' apply And.intro
  all_goals ring

theorem odd_four_squares (a b c d : ℤ) (hp : Odd (a+b+c+d)) :
    let u:=a+b+c+d
    let v:=a-b+c-d
    let w:=a+b-c-d
    let z:=a-b-c+d
    u^2+v^2+w^2+z^2=4*(a^2+b^2+c^2+d^2) ∧ u≠0 ∧ v≠0 ∧ w≠0 ∧ z≠0 := by
  dsimp
  obtain ⟨n,hn⟩ := hp
  exact ⟨by ring,by omega,by omega,by omega,by omega⟩

private def x := X 41 ++ [0,0,0,0,0,0,0,0,0,0,0,4,2,2,2,2,2,2,10,6,10,6]
private def y := Y 41 ++ [2,1,1,1,1,1,1,5,3,5,3,2,1,1,1,1,1,1,5,3,5,3]
private def z := Z 41 ++ [4,2,2,2,2,2,2,10,6,10,6,0,0,0,0,0,0,0,0,0,0,0]

/-- Includes the actual integer AP and both distance and symbol-budget checks. -/
theorem example_41 : ∃ x y z : List ℤ,
    x.length=30 ∧ y.length=30 ∧ z.length=30 ∧
    (∀ a∈x++y++z, 0≤a ∧ a<41) ∧
    value 41 x<value 41 y ∧ value 41 y<value 41 z ∧
    value 41 x+value 41 z=2*value 41 y ∧
    digitSum x=208 ∧ digitSum y=208 ∧ digitSum z=208 ∧
    energy x=6556 ∧ energy y=6556 ∧ energy z=6556 ∧
    highCount 41 x=4 ∧ highCount 41 y=4 ∧ highCount 41 z=4 ∧
    distance x z=30 ∧ distance x y=28 ∧ distance z y=28 := by
  refine ⟨x,y,z,?_⟩
  decide +kernel

def cubeSum (xs : List ℤ) := (xs.map fun a => a^3).sum

def X' (q v : ℤ) := [0,q-2,1,0,v,1,v-1,q-1]
def Y' (q v : ℤ) := [0,q-1,0,q-1,v,0,v,0]
def Z' (q v : ℤ) := [1,0,0,q-2,v-1,q-1,v,1]

theorem shifted_prefix (q v : ℤ) :
    value q (X' q v)+value q (Z' q v)=2*value q (Y' q v) ∧
    digitSum (X' q v)=digitSum (Y' q v) ∧ digitSum (Z' q v)=digitSum (Y' q v) ∧
    energy (X' q v)=energy (Y' q v)-2*(q+v-3) ∧
    energy (Z' q v)=energy (Y' q v)-2*(q+v-3) ∧
    cubeSum (X' q v)=cubeSum (Y' q v)-3*((q-1)*(q-2)+v*(v-1)) ∧
    cubeSum (Z' q v)=cubeSum (Y' q v)-3*((q-1)*(q-2)+v*(v-1)) := by
  simp [X',Y',Z',value,digitSum,energy,cubeSum]
  repeat' apply And.intro
  all_goals ring

private def x2 : List ℤ := [0,4094,1,0,2050,1,2049,4095,1704,1704,1704,1704,1959,1959,1959,1959,1959,1959,1959,1959,1959,1959,1897,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1665,1667,1667,1669,1708,1708,1708,1708,1961,1961,1961,1961,1961,1961,1961,1961,1961,1961,1899,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1747,1745,1745,1743]
private def y2 : List ℤ := [0,4095,0,4095,2050,0,2050,0,1706,1706,1706,1706,1960,1960,1960,1960,1960,1960,1960,1960,1960,1960,1898,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1960,1960,1960,1960,1960,1960,1960,1960,1960,1960,1898,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706,1706]
private def z2 : List ℤ := [1,0,0,4094,2049,4095,2050,1,1708,1708,1708,1708,1961,1961,1961,1961,1961,1961,1961,1961,1961,1961,1899,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1707,1747,1745,1745,1743,1704,1704,1704,1704,1959,1959,1959,1959,1959,1959,1959,1959,1959,1959,1897,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1705,1665,1667,1667,1669]

set_option maxRecDepth 2000 in
theorem example_4096 : ∃ x y z : List ℤ,
    x.length=94 ∧ y.length=94 ∧ z.length=94 ∧
    (∀ a∈x++y++z, 0≤a ∧ a<4096) ∧
    value 4096 x<value 4096 y ∧ value 4096 y<value 4096 z ∧
    value 4096 x+value 4096 z=2*value 4096 y ∧
    digitSum x=digitSum y ∧ digitSum z=digitSum y ∧
    energy x=energy y ∧ energy z=energy y ∧
    cubeSum x=cubeSum y ∧ cubeSum z=cubeSum y ∧
    highCount 4096 x=4 ∧ highCount 4096 y=4 ∧ highCount 4096 z=4 ∧
    distance x z=94 ∧ distance x y=92 ∧ distance z y=92 := by
  refine ⟨x2,y2,z2,?_⟩
  decide +kernel

#print axioms shifted_prefix
#print axioms example_4096
#print axioms prefix_identities
#print axioms odd_four_squares
#print axioms example_41
end SparseCarryShellPacket
