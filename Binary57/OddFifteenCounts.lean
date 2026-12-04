import Binary57.OddPositiveFrame
import Binary57.OddThirteenCounts

namespace Binary57.EightOdd.ModelInput
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8}
  {L:Submodule F (Word 6)} (H:ModelInput T L) (Q:L→F)

theorem fifteen_count_pattern (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (qz:Q 0=0) (X:PositiveFrame (H.positive Q))
    (inc:∀ c i,(∑ j:Fin 3,((X.rows c j i).val:ℤ))=if ∃ x:L,H.value x i=1 then 2 else 0)
    (p:L) (pv:p.val=D.markSum) (w6:wt (H.value p)=6) (q0:Q p=0)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ x:L,x.val≠0→(wt (T.eval x.val):ℤ)=
      2*((D.qBase x.val).val:ℤ)+4*(Q x).val+4*D.signedMarks 7 x.val)
    (lawO:∀ x∉L,(wt (T.eval x):ℤ)=2+2*((D.qBase x).val:ℤ)+4*D.signedMarks 7 x):
    ∃ t:Fin 3,oddCases (shortCounts (blockEmbed H.u) (blockEmbed H.v))
      (longCounts (blockEmbed H.u) (blockEmbed H.v)) t ∧
      (∀ c:Bool,((Finset.univ:Finset (Fin 3)).filter (fun i=>wt (X.rows c i)=6)).card=2-t.val) ∧
      (∀ x∈H.positive Q,wt x=4∨wt x=6) ∧
      (∀ x:L,wt (H.value x)=6→x≠p→H.value x∈H.positive Q):=by
  let a:=blockEmbed H.u
  let b:=blockEmbed H.v
  let Ω:=H.positive Q
  let I:Finset (Fin 8):=Finset.univ.filter (fun i=>∃ x:L,H.value x i=1)
  let A:Finset L:=Finset.univ.filter (fun x=>wt (H.value x)=6)
  have nons (x:L) (n:x≠p):x.val≠D.markSum:=fun e=>n (Subtype.ext (e.trans pv.symm))
  have good (x:Word 8) (xm:x∈Ω):wt x=4∨wt x=6:=by
    obtain ⟨v,vm,rfl⟩:=Finset.mem_image.mp xm
    have q:Q v=1:=(Finset.mem_filter.mp vm).2
    have v0:v≠0:=fun e=>zero_ne_one (qz.symm.trans ((congrArg Q e).symm.trans q))
    have vp:v≠p:=fun e=>zero_ne_one (q0.symm.trans ((congrArg Q e).symm.trans q))
    have nz:wt (H.value v)≠0:=fun z=>v0 (H.value_inj ((hammingNorm_eq_zero.mp z).trans H.value.map_zero.symm))
    have nt:wt (H.value v)≠2:=fun e=>zero_ne_one
       (((H.odd_nonsingular_weights hk ev br hi hr empty 2 Q par lawL lawO v (nons v vp)).1 e).symm.trans q)
    exact ((H.odd_inside_weights v).resolve_left nz).resolve_left nt
  have six (x:L) (w:wt (H.value x)=6) (n:x≠p):H.value x∈Ω:=
    (H.positive_iff Q x).mpr ((H.odd_nonsingular_weights hk ev br hi hr empty 2 Q par lawL lawO x (nons x n)).2 w)
  have pA:p∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,w6⟩
  have erase:(A.erase p).image H.value=Ω.filter (fun x=>wt x=6):=by
    ext x
    constructor
    · intro m
      obtain ⟨y,yc,rfl⟩:=Finset.mem_image.mp m
      obtain ⟨yn,ym⟩:=Finset.mem_erase.mp yc
      have e:wt (H.value y)=6:=(Finset.mem_filter.mp ym).2
      exact Finset.mem_filter.mpr ⟨six y e yn,e⟩
    · intro m
      obtain ⟨y,ym,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp m).1
      have q:Q y=1:=(Finset.mem_filter.mp ym).2
      exact Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr
        ⟨fun e=>zero_ne_one (q0.symm.trans ((congrArg Q e).symm.trans q)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2⟩⟩,rfl⟩
  have cA:1≤A.card:=Finset.card_pos.mpr ⟨p,pA⟩
  have c6: (Ω.filter (fun x=>wt x=6)).card=A.card-1:=by
    rw [←erase,Finset.card_image_of_injective _ H.value_inj,Finset.card_erase_of_mem pA]
  have e (x:Word 8) (xm:x∈Ω):(wt x:ℤ)=4+2*(if wt x=6 then 1 else 0):=by
    rcases good x xm with w|w <;> rw [w] <;> decide
  have cΩ:Ω.card=6:=X.cardinal
  have whole:(∑ x∈Ω,(wt x:ℤ))=22+2*(A.card:ℤ):=by
    have sum:=Finset.sum_congr (s₁:=Ω) rfl e
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,mul_one,cΩ,c6] at sum
    omega
  have each (c:Bool):(∑ j:Fin 3,(wt (X.rows c j):ℤ))=2*(I.card:ℤ):=H.positive_row_weights Q X inc c
  have z:=X.sum_rows (fun x=> (wt x:ℤ))
  rw [whole,each,each] at z
  have hi8:I.card≤8:=(Finset.card_le_univ I).trans (by decide : Fintype.card (Fin 8)≤8)
  have lo6:6≤I.card:=by omega
  let t:Fin 3:=⟨8-I.card,by omega⟩
  have counts (c:Bool):((Finset.univ:Finset (Fin 3)).filter (fun i=>wt (X.rows c i)=6)).card=2-t.val:=by
    have z:=Finset.sum_congr (s₁:=(Finset.univ:Finset (Fin 3))) rfl (fun j _=>e (X.rows c j) (X.row_mem c j))
    rw [each,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin] at z
    change _=2-(8-I.card)
    omega
  have image:A.image H.value=(Finset.univ:Finset (Word 8)).filter (fun x=>oddSpace a b x∧wt x=6):=by
    ext x
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨y,e,rfl⟩
      exact ⟨Finset.mem_univ _,(H.value_mem _).mp ⟨y,rfl⟩,(Finset.mem_filter.mp e).2⟩
    · rintro ⟨_,e,w⟩
      obtain ⟨y,rfl⟩:=(H.value_mem _).mpr e
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩,rfl⟩
  have pa:dot a fullEight=0:=(dot_comm _ _).trans ((block_range a).mp ⟨H.u,rfl⟩).2
  have pb:dot b fullEight=0:=(dot_comm _ _).trans ((block_range b).mp ⟨H.v,rfl⟩).2
  have num:omittedPairs (shortCounts a b) (longCounts a b)=A.card:=by
    rw [←number_of_sixes a b pa pb,←image,Finset.card_image_of_injective _ H.value_inj]
  have a0:a≠0:=fun e=>H.un (blockEmbed_inj (e.trans blockEmbed.map_zero.symm))
  have b0:b≠0:=fun e=>H.vn (blockEmbed_inj (e.trans blockEmbed.map_zero.symm))
  obtain ⟨f1,f2,f3,f4,f5,f6⟩:=block_counts_parity H.u H.v H.ort H.high
  refine ⟨t,odd_label_counts _ _ t (short_total a b) (long_total a b)
    ⟨f1,f2,f3,f4,f5,f6,nonzero_labels a b a0 b0 (fun e=>H.uv (blockEmbed_inj e)),?_,?_⟩,counts,good,six⟩
  · rw [num]
    exact cA
  · rw [num]
    change _=4*(8-(8-I.card))
    omega

end Binary57.EightOdd.ModelInput
