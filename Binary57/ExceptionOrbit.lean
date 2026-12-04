import Binary57.ExceptionCoset
namespace Binary57.Marks.ExceptionPlane
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (A:ExceptionPlane C)

private def base (z:F) (r:ℤ) := 28-2*(z.val:ℤ)+4*r
private def takeN (z:F) (r:ℤ) := if z=1 then r else 0
private def oddFlag (r:ℤ) : ℤ := (r:F).val
private theorem row_table (a b c d:ℤ) (u v:F) (ha:0≤a) (hb:0≤b) (hc:0≤c) (he:0≤d)
    (sum:a+b+c+d=1) :
    (base (u+1) b-base u a)^2+(base (v+1) d-base v c)^2 =
      40-32*(takeN u a+takeN (u+1) b+takeN v c+takeN (v+1) d) ∧
    oddFlag a+oddFlag b+oddFlag c+oddFlag d=1 := by
  have cases : (a=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=0 ∧ b=1 ∧ c=0 ∧ d=0) ∨
      (a=0 ∧ b=0 ∧ c=1 ∧ d=0) ∨ (a=0 ∧ b=0 ∧ c=0 ∧ d=1) := by omega
  rcases cases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    revert u v <;> decide

private def qOf (w:ℤ):F:=((w.toNat/2:ℕ):F)
private def rOf (w:ℤ):ℤ:=(w-28+2*(qOf w).val)/4
private theorem at_centre (x:A.H) (m:A.central x) :
    A.energy x=680 ∧ A.quad A.nsHeight x=4 ∧ A.quad A.flag x=1 := by
  let vals:=(A.sizes x,A.sizes (x+A.cH),A.sizes (x+A.eH),A.sizes (x+A.eH+A.cH))
  let pred (t:ℤ×ℤ×ℤ×ℤ) := (t.2.1-t.1)^2+(t.2.2.2-t.2.2.1)^2=680 ∧
    (takeN (qOf t.1) (rOf t.1)+takeN (qOf t.2.1) (rOf t.2.1)+takeN (qOf t.2.2.1) (rOf t.2.2.1)+takeN (qOf t.2.2.2) (rOf t.2.2.2)=4) ∧
    (oddFlag (rOf t.1)+oddFlag (rOf t.2.1)+oddFlag (rOf t.2.2.1)+oddFlag (rOf t.2.2.2)=1)
  have tab : ∀ t∈([(0,26,44,42),(26,0,42,44),(44,42,0,26),(42,44,26,0)] : List (ℤ×ℤ×ℤ×ℤ)),pred t := by decide
  have res:=tab vals (A.special_weights x m)
  exact res

theorem orbit_data (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (x:A.H) :
    A.energy x = 40-32*A.quad A.nsHeight x+(if A.central x then 768 else 0) ∧ A.quad A.flag x=1 := by
  by_cases m:A.central x
  · obtain ⟨he,hn,hf⟩:=A.at_centre x m
    rw [he,hn,if_pos m]; exact ⟨by decide,hf⟩
  rw [if_neg m,add_zero]
  have values (y:A.H) : A.sizes y=base (A.bit y) (A.rises y) := by
    have h:=four_height (ev (A.inc y)); change 4*A.rises y=A.sizes y-28+2*(A.bit y).val at h
    unfold base; linarith
  have ⟨a,b,c,d⟩:=A.positive_rises hd ev x m
  have table:=row_table _ _ _ _ (A.bit x) (A.bit (x+A.eH)) a b c d (A.quad_rises ev x)
  rw [←A.complementary ev x,←A.complementary ev (x+A.eH),←values,←values,←values,←values] at table
  exact table
end Binary57.Marks.ExceptionPlane
