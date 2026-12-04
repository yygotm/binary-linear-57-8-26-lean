import Binary57.NonzeroMarkProfile
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem eval_bounds (b:Word 6→ℤ) (nn:∀ y,0≤b y) (p:Word 6):
    0≤D.multEval b p ∧ D.multEval b p≤∑ y,b y:=by
  have row (y:Word 6):0≤b y*((D.quotientPair y p).val:ℤ) ∧ b y*((D.quotientPair y p).val:ℤ)≤b y:=by
    rcases Binary60.Low.bitCases (D.quotientPair y p) with z|z <;> simp only [z,ZMod.val_zero,ZMod.val_one,
      Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,le_refl,true_and,and_true] <;> exact nn y
  exact ⟨Finset.sum_nonneg (s:=Finset.univ) (fun y _=>(row y).1),Finset.sum_le_sum (fun y _=>(row y).2)⟩

theorem eval_period (b:Word 6→ℤ) (nn:∀ y,0≤b y) (p:Word 6) (zp:D.multEval b p=0) (t:Word 6):
    D.multEval b (t+p)=D.multEval b t:=by
  have rows:=Finset.sum_eq_zero_iff_of_nonneg (s:=(Finset.univ:Finset (Word 6)))
    (f:=fun y=>b y*((D.quotientPair y p).val:ℤ)) (fun y _=>mul_nonneg (nn y) (Int.natCast_nonneg _))
  have z:=rows.mp zp
  apply Finset.sum_congr rfl; intro y _
  have yz:=z y (Finset.mem_univ _)
  rcases mul_eq_zero.mp yz with byz|zero
  · rw [byz,zero_mul,zero_mul]
  · have bit:D.quotientPair y p=0:=by
      rcases Binary60.Low.bitCases (D.quotientPair y p) with k|k
      · exact k
      · rw [k,ZMod.val_one,Nat.cast_one] at zero; contradiction
    rw [map_add,bit,add_zero]

noncomputable def zeroEval (b:Word 6→ℤ) (p:Word 6):ℤ:=if D.multEval b p=0 then 1 else 0

 
theorem many_zero_eval (hr:Module.finrank F (radical C)=2) (b:Word 6→ℤ) (nn:∀ y,0≤b y) (zero:b 0=0)
    (small:(∑ y,b y)=3 ∨ (∑ y,b y)=4) (even:∀ p,2∣D.multEval b p) :
    8≤∑ p,D.zeroEval b p:=by
  let w:=D.multEval b; let z:=D.zeroEval b
  have stats:=D.eval_moments hr b zero
  have sq (i:ℤ):i ≤ i^2:=by
    by_cases z:i≤0
    · nlinarith [sq_nonneg i]
    · nlinarith [mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ i-1 by omega)]
  have sqs:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Word 6))) (fun y _=>sq (b y))
  have formula (p:Word 6):(w p)^2-6*w p+8=8*z p:=by
    have bound:=D.eval_bounds b nn p; have ev:=even p
    have bit:w p=0 ∨ w p=2 ∨ w p=4:=by change 0≤w p ∧ w p≤_ at bound; change 2∣w p at ev; omega
    rcases bit with k|k|k <;> change (w p)^2-6*w p+8=8*(if w p=0 then 1 else 0) <;> rw [k] <;> decide
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _=>formula p)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul] at sum
  change (∑ p,w p)=_ ∧ (∑ p,(w p)^2)=_ at stats
  rw [stats.1,stats.2] at sum
  change 8≤∑ p,z p; rcases small with k|k <;> rw [k] at sum sqs <;> omega
end Binary57.Chart
