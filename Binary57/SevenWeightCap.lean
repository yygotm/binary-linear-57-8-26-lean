import Binary57.FiveSevenFrequencies
import Binary57.EllipticPlaneWeights
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem seven_cap42 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (m:D.nConst=7)
    (top:∀ x:C,wt x.val≤44) : ∀ x:C,wt x.val≤42 := by
  intro x
  have even:=ev x
  have low:=top x
  by_contra! bad
  have wt44:wt x.val=44:=by omega
  by_cases rad:x∈radical C
  · rw [←D.root_range hr] at rad
    obtain ⟨u,rfl⟩:=rad
    by_cases z:u=0
    · subst u; change wt (D.coords (0:Word 6×Word 2)).val=44 at wt44
      simp [wt] at wt44
    change wt (D.word 0 u).val=44 at wt44
    have cap:=(D.five_seven_root_cap hk hd ev hf hi br hr empty (Or.inr m) u z).2
    have w:=D.ht_point hk ev (by omega) 0 u
    rw [wt44,qBase,map_zero,Submodule.coe_zero,show halfBit (0:Word 57)=0 by decide,ZMod.val_zero] at w
    omega
  · have high:=offrad_44_lambda hk hd ev hf hi br x rad wt44
    have lo:=Finset.sum_le_sum (s:=selected C) (fun (i:Fin 57) _=>
      (by decide : ∀ a b:F,(-1:ℤ)≤sign a*sign b) (halfBit (rep C i).val) (x.val i))
    change (∑ _i∈selected C,(-1:ℤ))≤lambda x at lo
    simp only [Finset.sum_const,nsmul_eq_mul,mul_neg,mul_one,marked_group D hr] at lo
    change -(D.nConst:ℤ)≤lambda x at lo
    omega
end Binary57.Chart
