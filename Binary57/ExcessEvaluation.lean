import Binary57.AuxiliaryDual
import Binary57.PairwiseOneEval
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
variable {C:BinaryCode 57} (D:Chart C 6 2)

structure ExcessEvaluation (n:ℕ) where
  point:Fin n→Word 6
  inj:Function.Injective point
  nonzero:∀ i,point i≠0
  complete:∀ p:Word 6,D.excess p=if p∈Finset.univ.image point then 1 else 0

namespace ExcessEvaluation
variable {D} {n:ℕ} (T:ExcessEvaluation D n)

noncomputable def eval : Word 6→ₗ[F] Word n:=D.evalPoints T.point

theorem eval_weight (u:Word 6):((wt (T.eval u)):ℤ)=D.multEval D.excess u:=by
  unfold wt
  rw [norm_eq_sum,Nat.cast_sum]
  change (∑ i:Fin n,((D.quotientPair (T.point i) u).val:ℤ))=_
  rw [multEval]
  simp only [T.complete,ite_mul,one_mul,zero_mul,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_image T.inj.injOn]

theorem exists_of_bits (D:Chart C 6 2) (n:ℕ) (bits:∀ x,D.excess x=0 ∨ D.excess x=1)
    (tot:(∑ x:Word 6,D.excess x)=n):Nonempty (ExcessEvaluation D n) := by
  let U:=Finset.univ.filter (fun x:Word 6=> D.excess x=1)
  have e (x:Word 6):D.excess x=if D.excess x=1 then 1 else 0:=by rcases bits x with h|h <;> simp [h]
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>e x)
  rw [tot,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at sum
  have dim:Fintype.card U=n:=by rw [Fintype.card_coe]; exact_mod_cast sum.symm
  let k:= (Fintype.equivFinOfCardEq dim).symm
  let p (i:Fin n):Word 6:=(k i).val
  have k1 (i:Fin n):D.excess (p i)=1:=(Finset.mem_filter.mp (k i).property).2
  refine ⟨⟨p,fun i j eq=>k.injective (Subtype.ext eq),fun i h=>?_,fun x=>?_⟩⟩
  · have z:=k1 i
    rw [h,show D.excess 0=0 by simp [excess,auxD]] at z
    exact zero_ne_one z
  · rw [e x]
    have E:x∈Finset.univ.image p ↔ D.excess x=1:=by
      constructor
      · rintro m
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m
        exact k1 i
      · intro m
        let v:U:=⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩⟩
        exact Finset.mem_image.mpr ⟨k.symm v,Finset.mem_univ _,congrArg Subtype.val (k.apply_symm_apply v)⟩
    simp only [E]

end ExcessEvaluation

theorem thirteen_36_embeds_fourier (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (zero:D.markSum=0) (w:mass (D.auxG 6)=36) :
    ∃ (T:ExcessEvaluation D 10) (E:Word 6≃ₗ[F] Word 6) (Q:Word 6→F),
      (∀ x,Q x=D.auxG 6 (E x)+D.auxG 6 0) ∧
      (∀ x y,Q (x+y)=Q x+Q y+D.quotientPair y (E x)) ∧
      (∀ x,D.FT (fun y=>sign (D.auxG 6 y)) x=(-8)*sign (Q x)) ∧
      Function.Injective T.eval ∧ (∀ x,2∣wt (T.eval x)) ∧ (∀ x,wt (T.eval x)≤8) ∧
      (∀ i,D.auxG 6 (T.point i)=0) ∧
      (∀ x,((wt (T.eval x)/2:ℕ):F)=D.qBase x+Q x) := by
  have c:=D.thirteen_zero_aux hk hd ev hf hi br hr empty m zero
  dsimp only at c
  rw [w] at c
  have tot:(∑ y,D.excess y)=10:=by omega
  obtain ⟨E,Q,f,p,four,q⟩:=D.thirteen_36_eval_fourier hk ev br hr hf m zero w
  obtain ⟨T⟩:=ExcessEvaluation.exists_of_bits D 10 c.2.2.1 tot
  have wt0:wt (T.eval 0)=0:=by simp [wt]
  have q0:Q 0=0:=by rw [f,map_zero,CharTwo.add_self_eq_zero]
  have mass0:D.qBase 0=0:=by simp [qBase,halfBit]
  have lo (x:Word 6) (hx:x≠0):2≤wt (T.eval x):=by
    have r:=q x hx
    rw [←T.eval_weight] at r
    have z:((Q x).val:ℤ)≤1:=by have h:=(Q x).val_lt; omega
    have nn:0≤D.planeMarkMass x:=Finset.sum_nonneg (fun p _=>by unfold atom; split <;> omega)
    omega
  have inj:Function.Injective T.eval:=by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro x x0
    by_contra n
    have a:=lo x n; simp [x0,wt] at a
  have even (x:Word 6):2∣wt (T.eval x):=by
    by_cases h:x=0
    · subst x; rw [wt0]; exact dvd_zero _
    · have r:=q x h
      rw [←T.eval_weight] at r
      omega
  have upper (x:Word 6):wt (T.eval x)≤8:=by
    by_cases h:x=0
    · rw [h,wt0]; decide
    have r:=q x h
    rw [←T.eval_weight] at r
    rcases Binary60.Low.bitCases (D.qBase x) with e|e
    · rw [e,ZMod.val_zero,D.mark_mass_indicator hi hr] at r
      split_ifs at r <;> omega
    · rw [e,ZMod.val_one,D.mark_singular hk ev br hi hr empty x e] at r
      omega
  have disj (i:Fin 10):D.auxG 6 (T.point i)=0:=by
    rcases Binary60.Low.bitCases (D.auxG 6 (T.point i)) with h|h
    · exact h
    · have mp:T.point i∈Binary60.Low.supp (D.auxG 6):=by
        rw [Binary60.Low.mem_supp,h]; exact one_ne_zero
      have v:D.excess (T.point i)=1:=by rw [T.complete,if_pos (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)]
      have low:=Finset.single_le_sum (f:=D.excess) (s:=Binary60.Low.supp (D.auxG 6)) (fun y _=>by
        rcases c.2.2.1 y with z|z <;> rw [z] <;> decide) mp
      rw [v] at low
      omega
  refine ⟨T,E,Q,f,p,four,inj,even,upper,disj,fun x=>?_⟩
  by_cases e:x=0
  · rw [e,wt0,q0,mass0]; decide
  have a:=q x e
  rw [←T.eval_weight] at a
  have t:(wt (T.eval x)/2:ℕ)%2 = ((D.qBase x).val+(Q x).val)%2:=by omega
  have h:=congrArg (fun d:ℕ=>(d:F)) t
  rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at h
  exact h

theorem thirteen_36_embeds (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (zero:D.markSum=0) (w:mass (D.auxG 6)=36) :
    ∃ (T:ExcessEvaluation D 10) (E:Word 6≃ₗ[F] Word 6) (Q:Word 6→F),
      (∀ x,Q x=D.auxG 6 (E x)+D.auxG 6 0) ∧
      (∀ x y,Q (x+y)=Q x+Q y+D.quotientPair y (E x)) ∧
      Function.Injective T.eval ∧ (∀ x,2∣wt (T.eval x)) ∧ (∀ x,wt (T.eval x)≤8) ∧
      (∀ i,D.auxG 6 (T.point i)=0) ∧
      (∀ x,((wt (T.eval x)/2:ℕ):F)=D.qBase x+Q x) := by
  obtain ⟨T,E,Q,f,p,_,inj,even,cap,disj,half⟩:=D.thirteen_36_embeds_fourier hk hd ev hf hi br hr empty m zero w
  exact ⟨T,E,Q,f,p,inj,even,cap,disj,half⟩

theorem thirteen_exception_singular (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (m:D.nConst=13) (zero:D.markSum=0)
    (w:mass (D.auxG 6)=36) (T:ExcessEvaluation D 10) (x:Word 6)
    (e:wt (T.eval x)=2 ∨ wt (T.eval x)=8) : D.qBase x=0 := by
  apply (Binary60.Low.bitCases _).resolve_right
  intro q
  have nz:x≠0:=by intro eq; rw [eq,show D.qBase 0=0 by simp [qBase,halfBit]] at q; exact zero_ne_one q
  obtain ⟨E,Q,f,p,h⟩:=D.thirteen_36_eval hk ev br hr hf m zero w
  have a:=h x nz
  rw [q,ZMod.val_one,D.mark_singular hk ev br hi hr empty x q,←T.eval_weight] at a
  have z:(Q x).val≤1:=Nat.le_of_lt_succ (Q x).val_lt
  omega
end Binary57.Chart
