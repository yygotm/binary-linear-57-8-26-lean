import Binary57.EllipticSmallK
import Binary57.IsotropicSplit
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private def basisMate (i:Fin 8) : M:=Isotropic.unit 8 (mate i)
private theorem basis_read (i:Fin 8) (x:M) : stdPair 4 0 (basisMate i) x=x i := by
  rw [←pair_standard]; fin_cases i <;> simp [layerPair,dot,switched,basisMate,Isotropic.unit,mate,Pi.single_apply,Fin.sum_univ_succ]
private def Q (x:M) : F := x 0*x 1+x 2*x 3+x 4*x 5+x 6*x 7
private theorem Q_add (x y:M) : Q (x+y)=Q x+Q y+stdPair 4 0 x y := by
  rw [←pair_standard]; simp [Q,layerPair,dot,switched,mate,Fin.sum_univ_succ]; ring

theorem marked_parity {C:BinaryCode 57} (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=0) : 2∣(nonsing C).card := by
  obtain ⟨e,form⟩:=coordinates_of_rank (k:=4) (r:=0) hk ev hr
  let v (i:Fin 57) : M:=e.symm (rep C i)
  have mark (i:Fin 57) : marked C i := by
    have h:i∈selected C:=by rw [all_marked hr]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp h).2
  have coord (i:Fin 57) (j:Fin 8) : v i j=(e (basisMate j)).val i := by
    rw [←basis_read j (v i),←form,show e (v i)=rep C i from e.apply_symm_apply _,rep_at (mark i)]
  have zero:(∑ i,v i)=0 := by
    funext j; rw [Finset.sum_apply]; simp_rw [coord]
    have w:= (ZMod.natCast_eq_zero_iff _ 2).mpr (ev (e (basisMate j)))
    change ((hammingNorm (e (basisMate j)).val:ℕ):F)=0 at w
    rw [norm_eq_sum,Nat.cast_sum] at w
    simpa only [ZMod.natCast_zmod_val,Pi.zero_apply] using w
  let f:M →+ F := {
    toFun:=fun x=>halfBit (e x).val-Q x
    map_zero':=by simp [halfBit,Q]
    map_add':=fun x y=>by rw [map_add,halfBit_add ev,Q_add,form]; abel }
  have sums := map_sum f v Finset.univ
  rw [zero,map_zero] at sums
  change 0=∑ i:Fin 57,(halfBit (e (v i)).val-Q (v i)) at sums
  simp_rw [show ∀ i,e (v i)=rep C i from fun i=>e.apply_symm_apply _] at sums
  rw [Finset.sum_sub_distrib] at sums
  have pair (i j:Fin 8) : (∑ t,v t i*v t j)=stdPair 4 0 (basisMate i) (basisMate j) := by
    simp_rw [coord]; exact form _ _
  have qsum : (∑ i,Q (v i))=0 := by
    simp only [Q,Finset.sum_add_distrib,pair]; decide
  rw [qsum,sub_zero] at sums
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  rw [nonsing,all_marked hr,Finset.card_filter,Nat.cast_sum]
  convert sums.symm using 1; apply Finset.sum_congr rfl; intro i _
  exact (by decide : ∀ a:F,((if a=1 then 1 else 0:ℕ):F)=a) _

theorem elliptic_mark_cases {C:BinaryCode 57} (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) : (nonsing C).card=0 ∨ (6≤(nonsing C).card ∧ 2∣(nonsing C).card) := by
  have two:=marked_parity hk ev hr
  by_cases z:(nonsing C).card=0
  · exact Or.inl z
  · have le:=no_two_to_four hk hd ev hf hi ell hr top (by omega)
    exact Or.inr ⟨by omega,two⟩
end Binary57.Marks
