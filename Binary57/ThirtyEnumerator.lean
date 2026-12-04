import Binary57.ThirtyResidual
namespace Binary57.Thirty
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 6144
noncomputable def multiplicity {n} (C : BinaryCode n) (d : ℕ) := (Finset.univ.filter (fun x:C => wt x.val=d)).card

theorem enumerator {C : BinaryCode 30} (hk : rank C=6) (hd : HasMinDistanceAtLeast C 14)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) :
    ∀ w, multiplicity C w=if w=0 ∨ w=30 then 1 else if w=14 ∨ w=16 then 31 else 0 := by
  obtain ⟨c,hc⟩ := has_thirty hk hd ev hf
  have one : c.val=fun _ => 1 := maximal_outside c.val (by simpa only [Fintype.card_fin] using hc)
  have complement (x:C) : wt x.val+wt (x+c).val=30 := by
    change wt x.val+wt (x.val+c.val)=_
    simp only [wt,norm_eq_sum,←Finset.sum_add_distrib,Pi.add_apply,one]
    have h (i:Fin 30) : (x.val i).val+(x.val i+1).val=1 := (by decide : ∀ b:F,b.val+(b+1).val=1) _
    simp_rw [h]; simp
  have z (x:C) : wt x.val=0 ↔ x=0 :=
    ⟨fun h => Subtype.ext (hammingNorm_eq_zero.mp h),fun e => by simp [e,wt]⟩
  have high (x:C) : wt x.val=30 ↔ x=c := by
    constructor
    · intro w; have t : wt (x+c).val=0 := by have := complement x; omega
      exact Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val ((z _).mp t)))
    · rintro rfl; exact hc
  have choices (x:C) : wt x.val=0 ∨ wt x.val=14 ∨ wt x.val=16 ∨ wt x.val=30 := by
    by_cases q : x=c
    · exact Or.inr (Or.inr (Or.inr ((high x).mpr q)))
    have cap := far hd x c q; have op := weight_options hk hd ev x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at op; omega
  have m0 : multiplicity C 0=1 := by simp [multiplicity,z,Finset.card_filter]
  have m30 : multiplicity C 30=1 := by simp [multiplicity,high,Finset.card_filter]
  have ind (i:ℕ) : (∑ x:C,if wt x.val=i then (1:ℕ) else 0)=multiplicity C i := by simp [multiplicity]
  have balance := Equiv.sum_comp (Equiv.addRight c) (fun x:C => if wt x.val=14 then (1:ℕ) else 0)
  change (∑ x:C,if wt (x+c).val=14 then (1:ℕ) else 0)=_ at balance
  have eq (x:C) : wt (x+c).val=14 ↔ wt x.val=16 := by have := complement x; omega
  simp_rw [eq] at balance; rw [ind,ind] at balance
  have row (x:C) : (if wt x.val=0 then 1 else 0)+(if wt x.val=14 then 1 else 0)+
      (if wt x.val=16 then 1 else 0)+(if wt x.val=30 then 1 else 0)=(1:ℕ) := by
    rcases choices x with h|h|h|h <;> simp [h]
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => row x)
  have card : Fintype.card C=64 := by rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=6 from hk]; decide
  simp only [Finset.sum_add_distrib,ind,m0,m30,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,mul_one] at total
  intro w
  by_cases a:w=0; · simpa [a] using m0
  by_cases b:w=30; · simpa [b] using m30
  by_cases l:w=14; · simp [l]; omega
  by_cases r:w=16; · simp [r]; omega
  simp only [a,b,l,r,or_self,ite_false]
  apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx; have v := (Finset.mem_filter.mp hx).2; have := choices x; omega
end Binary57.Thirty
