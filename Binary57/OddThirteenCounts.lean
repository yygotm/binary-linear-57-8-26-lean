import Binary57.OddAuxFrameTwos
import Binary57.OddPairCounts
import Binary57.OddLabelParity

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem nonzero_labels (a b:Word 8) (ha:a≠0) (hb:b≠0) (ab:a≠b) :
    ∀ i:Fin 3,∃ j:Fin 3,j≠i ∧ 0<shortCounts a b j.succ+longCounts a b j.succ:=by
  intro i
  by_contra! C
  have all (u:Fin 8):label a b u=0∨label a b u=i.succ:=by
    refine Fin.cases (motive:=fun j:Fin 4=>label a b u=j→label a b u=0∨label a b u=i.succ) (fun h=>Or.inl h) (fun j h=>?_) (label a b u) rfl
    by_cases e:j=i
    · exact Or.inr (h.trans (congrArg Fin.succ e))
    have n:=C j e
    obtain ⟨w,rfl⟩:=(finSumFinEquiv:Fin 3⊕Fin 5≃Fin 8).surjective u
    cases w with
    | inl k =>
      have z:0<shortCounts a b j.succ:=Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      omega
    | inr k =>
      have z:0<longCounts a b j.succ:=Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      omega
  have h : ∀ j:Fin 3,
    ((∀ a b:F,(⟨a.val+2*b.val,by have h:=a.val_lt; have k:=b.val_lt; omega⟩:Fin 4)=0∨(⟨a.val+2*b.val,by have h:=a.val_lt; have k:=b.val_lt; omega⟩:Fin 4)=j.succ→b=0) ∨
    (∀ a b:F,(⟨a.val+2*b.val,by have h:=a.val_lt; have k:=b.val_lt; omega⟩:Fin 4)=0∨(⟨a.val+2*b.val,by have h:=a.val_lt; have k:=b.val_lt; omega⟩:Fin 4)=j.succ→a=0) ∨
    (∀ a b:F,(⟨a.val+2*b.val,by have h:=a.val_lt; have k:=b.val_lt; omega⟩:Fin 4)=0∨(⟨a.val+2*b.val,by have h:=a.val_lt; have k:=b.val_lt; omega⟩:Fin 4)=j.succ→a=b)):=by
      decide
  rcases h i with z|z|z
  · exact hb (funext (fun u=>z (a u) (b u) (all u)))
  · exact ha (funext (fun u=>z (a u) (b u) (all u)))
  · exact ab (funext (fun u=>z (a u) (b u) (all u)))

namespace ModelInput
variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8}
  {L:Submodule F (Word 6)} (H:ModelInput T L) (Q:L→F)

theorem thirteen_count_pattern (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (dim:Module.finrank F L=4)
    (F0:FrameProperties (H.singularFrame Q)) (p:L) (pv:p.val=D.markSum)
    (ns:D.markSum≠0) (w2:wt (H.value p)=2) (q1:Q p=1)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ x:L,x.val≠0→(wt (T.eval x.val):ℤ)=
      2*((D.qBase x.val).val:ℤ)+4*(Q x).val+4*D.signedMarks 6 x.val)
    (lawO:∀ x∉L,(wt (T.eval x):ℤ)=2+2*((D.qBase x).val:ℤ)+4*D.signedMarks 6 x):
    thirteenPattern (shortCounts (blockEmbed H.u) (blockEmbed H.v))
      (longCounts (blockEmbed H.u) (blockEmbed H.v)):=by
  let a:=blockEmbed H.u
  let b:=blockEmbed H.v
  let A (j:ℕ):Finset L:=Finset.univ.filter (fun x=>wt (H.value x)=j)
  have count2:(A 2).card=3:=
    (H.frame_root_counts Q hk ev br hi hr empty 1 (by decide) F0 p pv ns w2 q1 par lawL lawO).2
  let O:Finset L:=Finset.univ.filter (fun x=>D.qBase x.val=1)
  have bits (x:L):D.qBase x.val=1↔wt (H.value x)=2∨wt (H.value x)=6:=by
    have e:=par x.val
    rw [if_pos x.property,add_zero] at e
    change ((wt (T.eval x.val)/2:ℕ):F)=D.qBase x.val at e
    rw [←H.value_weight x] at e
    rcases H.odd_inside_weights x with w|w|w|w <;> rw [w] at e ⊢ <;> rw [←e] <;> decide
  have union:O=A 2∪A 6:=by
    ext x
    simp only [O,A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,bits]
  have disj:Disjoint (A 2) (A 6):=Finset.disjoint_left.mpr (fun x j k=>by
    have a:wt (H.value x)=2:=(Finset.mem_filter.mp j).2
    have b:wt (H.value x)=6:=(Finset.mem_filter.mp k).2
    omega)
  have sz:Fintype.card L=16:=by rw [Module.card_eq_pow_finrank (K:=F) (V:=L),dim]; decide
  have o8:O.card=8:=by
    have z:=H.inside_sign_balance
    have r (x:L):sign (D.qBase x.val)=1-2*(if D.qBase x.val=1 then (1:ℤ) else 0):=
      (by decide : ∀ b:F,sign b=1-2*(if b=1 then (1:ℤ) else 0)) _
    simp only [r,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one,Finset.card_univ,sz] at z
    change (16:ℤ)-2*↑O.card=0 at z
    omega
  have count6:(A 6).card=5:=by rw [union,Finset.card_union_of_disjoint disj,count2] at o8; omega
  have image (w:ℕ):(A w).image H.value=(Finset.univ:Finset (Word 8)).filter (fun x=>oddSpace a b x∧wt x=w):=by
    ext x
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨z,e,rfl⟩
      exact ⟨Finset.mem_univ _,(H.value_mem _).mp ⟨z,rfl⟩,(Finset.mem_filter.mp e).2⟩
    · rintro ⟨_,e,w0⟩
      obtain ⟨z,rfl⟩:=(H.value_mem _).mpr e
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w0⟩,rfl⟩
  have pa:dot a fullEight=0:=(dot_comm _ _).trans ((block_range a).mp ⟨H.u,rfl⟩).2
  have pb:dot b fullEight=0:=(dot_comm _ _).trans ((block_range b).mp ⟨H.v,rfl⟩).2
  have a0:a≠0:=fun e=>H.un (blockEmbed_inj (e.trans blockEmbed.map_zero.symm))
  have b0:b≠0:=fun e=>H.vn (blockEmbed_inj (e.trans blockEmbed.map_zero.symm))
  obtain ⟨f1,f2,f3,f4,f5,f6⟩:=block_counts_parity H.u H.v H.ort H.high
  apply thirteen_labels _ _ (short_total a b) (long_total a b)
    ⟨f1,f2,f3,f4,f5,f6,nonzero_labels a b a0 b0 (fun e=>H.uv (blockEmbed_inj e)),?_,?_⟩
  · rw [←two_words_card,show twoWords a b=(A 2).image H.value from (image 2).symm,
      Finset.card_image_of_injective _ H.value_inj,count2]
  · rw [←number_of_sixes a b pa pb,←image,Finset.card_image_of_injective _ H.value_inj,count6]

end ModelInput
end Binary57.EightOdd
