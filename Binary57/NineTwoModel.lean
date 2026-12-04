import Binary57.NineFourthSlice
namespace Binary57.Chart.NineTwoModel
open BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

abbrev V := Word 2×Word 4
def Q (x:V):F:=anis x.1+hyp4 x.2
def polar (x y:V):F:=qPair x.1 y.1+wPair x.2 y.2
def f (r:Word 4) (c:F) (x:V):F :=
  spike4 x.2+(if x.1=both2 then hyp4 x.2+dot x.2 r+c else 0)
def sing (r:Word 4) (c:F) := Omega4.filter (fun w=>f r c (both2,w)=1)
def nonsingModel (r:Word 4) (c:F) := Finset.univ.filter (fun x:V=>Q x=1 ∧ f r c x=1)
def charge (r:Word 4) (c:F) (x:V):ℤ:=
  ∑ y:V,if f r c y=1 then (polar x y).val else 0

theorem profiles : ∀ r:Word 4,∀ c:F,(sing r c).card≤2→
    (r=0 ∧ c=1 ∧ (sing r c).card=0 ∧ (nonsingModel r c).card=11) ∨
    (r≠0 ∧ hyp4 r=0 ∧ c=0 ∧ (sing r c).card=2 ∧ (nonsingModel r c).card=7) ∨
    (hyp4 r=1 ∧ c=1 ∧ (sing r c).card=2 ∧ (nonsingModel r c).card=5) := by decide +kernel

private theorem singular_coords : ∀ r:Word 4,∀ c:F,∀ x:V,x≠0→
  (Q x=0 ∧ f r c x=1 ↔ ((x.1=both2) ∧ x.2∈sing r c)) := by decide +kernel

theorem singular_iff (r:Word 4) (c:F) (x:V) (nz:x≠0) :
    (Q x=0 ∧ f r c x=1 ↔ ∃ w∈sing r c,x=(both2,w)) := by
  rw [singular_coords r c x nz]
  constructor
  · intro ⟨h,m⟩
    exact ⟨x.2,m,Prod.ext h rfl⟩
  · rintro ⟨w,m,rfl⟩
    exact ⟨rfl,m⟩

theorem charge_zero : ∀ x:V,Q x=0→x≠0→charge 0 1 x≤8 := by decide +kernel
theorem charge_zero_marks : charge 0 1 (xy,0)=10 ∧ charge 0 1 (yy,0)=10 := by decide +kernel

theorem charge_seven : ∀ r:Word 4,r≠0→hyp4 r=0→
  (charge r 0 (xy,0)=8 ∧ charge r 0 (yy,0)=8) ∧
  ∀ x:V,Q x=0→x≠0→charge r 0 x≤6 := by decide +kernel

theorem charge_five : ∀ r:Word 4,hyp4 r=1→
  (charge r 1 (xy,0)=6 ∧ charge r 1 (yy,0)=6) ∧
  ∀ x:V,Q x=0→x≠0→
    charge r 1 x≤4+2*(if f r 1 x=1 then 1 else 0) := by decide +kernel

theorem support_mark_zero : ∀ r:Word 4,∀ c:F,f r c (0,0)=1 := by decide
end Binary57.Chart.NineTwoModel
