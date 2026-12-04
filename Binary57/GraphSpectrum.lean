import Binary57.PolarFourier
import Binary57.SymplecticCode
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
variable {C:BinaryCode 57}

 


theorem affine_floor (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (S:Finset C) (h:C) (half:∀ x∈S,dot x.val h.val=1) :
    -(8*(S.card:ℤ))≤∑ x∈S,∑ y∈S,K x y := by
  let g (x:C) : ℤ := if x∈S then 1 else 0
  let u (x:C) := g x-g (x+h)
  have hh (x:C) : x+h+h=x := Subtype.ext (funext fun i => (by decide : ∀ a b:F,a+b+b=a) _ _)
  have minus (x:C) (m:x∈S) : K x h= -1 := by unfold K; rw [half x m]; decide
  have transformG (x:C) : transform g x=∑ y∈S,K x y := by simp [transform,g,ite_mul,Finset.sum_ite_mem]
  have trG (x:C) : transform g (x+h)= -transform g x := by
    rw [transformG,transformG,←Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y m
    rw [kernel_shift,kernel_sym h y,minus y m]; ring
  have mulShift (x:C) : (∑ y:C,g (y+h)*K x y)=K x h*transform g x := by
    have k := Equiv.sum_comp (Equiv.addRight h) (fun y:C => g (y+h)*K x y)
    change (∑ y:C,g (y+h+h)*K x (y+h))=∑ y:C,g (y+h)*K x y at k
    rw [←k]; simp only [hh,kernel_second,transform,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro _ _; ring
  have tu (x:C) : transform u x=(1-K x h)*transform g x := by
    change (∑ y:C,(g y-g (y+h))*K x y)=_
    simp only [sub_mul,Finset.sum_sub_distrib,mulShift]; change transform g x-_=_
    ring
  have trU (x:C) : transform u (x+h)= -transform u x := by
    rw [tu,tu,trG,kernel_shift,show K h h=1 by unfold K; rw [Symplectic.alternating ev]; decide]; ring
  have p := Equiv.sum_comp (Equiv.addRight h) (fun x:C => g (x+h)*transform u x)
  change (∑ x:C,g (x+h+h)*transform u (x+h))=∑ x:C,g (x+h)*transform u x at p
  simp only [hh,trU,mul_neg,Finset.sum_neg_distrib] at p
  have on (x:C) : g x*transform u x=2*(g x*transform g x) := by
    by_cases m:x∈S
    · rw [tu,minus x m]; ring
    · simp [g,m]
  have interaction : (∑ x:C,u x*transform u x)=4*∑ x∈S,∑ y∈S,K x y := by
    change (∑ x:C,(g x-g (x+h))*transform u x)=_
    rw [show (∑ x:C,(g x-g (x+h))*transform u x)=(∑ x:C,g x*transform u x)-∑ x:C,g (x+h)*transform u x by simp [sub_mul,Finset.sum_sub_distrib],←p]
    simp_rw [on]; rw [←Finset.mul_sum]
    have z : (∑ x:C,g x*transform g x)=∑ x∈S,∑ y∈S,K x y := by simp [g,ite_mul,transformG,Finset.sum_ite_mem]
    rw [z]; ring
  have pt (x:C) : (u x)^2≤g x+g (x+h) := by
    by_cases a:x∈S <;> by_cases b:x+h∈S <;> simp [u,g,a,b]
  have norm := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => pt x)
  have gtr := Equiv.sum_comp (Equiv.addRight h) g
  change (∑ x:C,g (x+h))=∑ x:C,g x at gtr
  have total : (∑ x:C,g x)=(S.card:ℤ) := by simp [g,Finset.sum_ite_mem]
  rw [Finset.sum_add_distrib,gtr,total] at norm
  have floor:=transform_floor hk hr u; rw [interaction] at floor; omega
end Binary57.Marks
