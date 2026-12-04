import Binary57.FrameFull
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
 

theorem nine_short_words {X : Type*} [DecidableEq X] (S : Finset X) (v : X → Word 57) (p : Fin 57)
    (size : S.card=8) (off : ∀ x∈S,v x p=0) (single : ∀ x∈S,wt (v x)=30)
    (pair : ∀ x∈S,∀ y∈S,x≠y → 32≤wt (v x+v y)) : False := by
  let a (x : X) (j : Fin 57) : ℤ := ((v x j).val:ℤ)
  let count := fun j => ∑ x∈S,a x j
  have rows (x y : X) : (wt (v x+v y):ℤ)=
      ∑ j,(a x j+a y j-2*a x j*a y j) := by
    simp only [wt,norm_eq_sum,Nat.cast_sum,Pi.add_apply]
    exact Finset.sum_congr rfl (fun j _ =>
      (by decide : ∀ a b : F,((a+b).val:ℤ)=a.val+b.val-2*a.val*b.val) _ _)
  have singleRow (x : X) : (wt (v x):ℤ)=∑ j,a x j := by simp only [wt,norm_eq_sum,Nat.cast_sum,a]
  have lower (x : X) (hx : x∈S) :
      (224:ℤ) ≤ ∑ y∈S,(wt (v x+v y):ℤ) := by
    have h := Finset.sum_le_sum (s:=S) (fun y hy => (show (if x=y then (0:ℤ) else 32)≤wt (v x+v y) by
      split_ifs with e
      · positivity
      · exact_mod_cast pair x hx y hy e))
    rw [Finset.sum_ite] at h
    have eq : S.filter (fun y => ¬x=y)=S.erase x := by ext y; simp [eq_comm,and_comm]
    simpa [eq,Finset.card_erase_of_mem hx,size] using h
  have sumLower := Finset.sum_le_sum (s:=S) lower
  have singleSum := Finset.sum_congr rfl (fun x hx => congrArg Int.ofNat (single x hx))
  change (∑ x∈S,(wt (v x):ℤ))=∑ _∈S,(30:ℤ) at singleSum
  simp only [Finset.sum_const,size,nsmul_eq_mul] at sumLower singleSum
  have combined : 2*(∑ x∈S,(wt (v x):ℤ))+(∑ x∈S,∑ y∈S,(wt (v x+v y):ℤ))=
      ∑ j,2*count j*(9-count j) := by
    simp_rw [rows,singleRow]
    rw [Finset.sum_comm (s:=S) (t:=Finset.univ),Finset.mul_sum]
    conv_lhs => enter [2,2,x]; rw [Finset.sum_comm (s:=S) (t:=Finset.univ)]
    rw [Finset.sum_comm (s:=S) (t:=Finset.univ),←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,size,nsmul_eq_mul,
      ← Finset.mul_sum,← Finset.sum_mul,count,Nat.cast_ofNat]; ring
  have z : count p=0 := Finset.sum_eq_zero (fun x hx => by simp [a,off x hx])
  have upper (j : Fin 57) : 2*count j*(9-count j)≤(if j=p then 0 else 40) := by
    split_ifs with e
    · simp [e,z]
    · have d : count j≤4 ∨ 5≤count j := by omega
      rcases d with h|h
      · nlinarith [mul_nonneg (show 0≤4-count j by omega) (show 0≤5-count j by omega)]
      · nlinarith [mul_nonneg (show 0≤count j-4 by omega) (show 0≤count j-5 by omega)]
  have U := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => upper j)
  rw [Finset.sum_ite] at U
  have eq : (Finset.univ.filter (fun j : Fin 57 => ¬j=p))=Finset.univ.erase p := by ext; simp
  simp [eq,Finset.card_erase_of_mem] at U; omega
end Binary57
