import Binary57.OddAuxWeights

namespace Binary57.EightOdd.ModelInput
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2510000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8}
  {L:Submodule F (Word 6)} (H:ModelInput T L) (Q:L→F)

theorem frame_weight_values (x:Word 8) (m:x∈H.singularFrame Q):
    wt x=2∨wt x=4∨wt x=6:=by
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp m
  have n:wt (H.value y)≠0:=fun z=>
    (Finset.mem_filter.mp hy).2.1 (H.value_inj ((hammingNorm_eq_zero.mp z).trans H.value.map_zero.symm))
  exact (H.odd_inside_weights y).resolve_left n

theorem frame_weight_partition (F:FrameProperties (H.singularFrame Q)):
    ((H.singularFrame Q).filter (fun x=>wt x=2)).card=
      2+((H.singularFrame Q).filter (fun x=>wt x=6)).card :=by
  let Γ:=H.singularFrame Q
  have size:=F.size
  have w:=F.weight
  change Γ.card=5 at size
  change (∑ x∈Γ,(wt x:ℤ))=16 at w
  have row (x:Word 8) (m:x∈Γ):
      (wt x:ℤ)=4-2*(if wt x=2 then 1 else 0)+2*(if wt x=6 then 1 else 0):=by
    rcases H.frame_weight_values Q x m with r|r|r <;> rw [r] <;> decide
  have z:=Finset.sum_congr (s₁:=Γ) rfl row
  have t (k:ℕ):(∑ x∈Γ,if wt x=k then (1:ℤ) else 0)=((Γ.filter (fun x=>wt x=k)).card:ℤ):=by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,t,t,
    Finset.sum_const,nsmul_eq_mul,size,w] at z
  change (Γ.filter (fun x=>wt x=2)).card=2+(Γ.filter (fun x=>wt x=6)).card
  omega

theorem frame_root_counts (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (h:Fin 3) (h2:h≠2)
    (F0:FrameProperties (H.singularFrame Q))
    (s:L) (sv:s.val=D.markSum) (ns:D.markSum≠0)
    (ws:wt (H.value s)=(if h=1 then 2 else 6)) (qs:Q s=(if h=1 then 1 else 0))
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks (5+h.val) p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks (5+h.val) p):
    let Γ:=H.singularFrame Q
    ((Γ.filter (fun x=>wt x=2)).card=(if h=1 then 2 else 3)) ∧
    ((Finset.univ.filter (fun x:L=>wt (H.value x)=2)).card=3) :=by
  let Γ:=H.singularFrame Q
  let A:=Finset.univ.filter (fun x:L=>wt (H.value x)=2)
  have tw:=H.frame_weight_partition Q F0
  change (Γ.filter (fun x=>wt x=2)).card=2+(Γ.filter (fun x=>wt x=6)).card at tw
  have nn:s≠0:=fun e=>ns (sv.symm.trans (congrArg Subtype.val e))
  have six (x:Word 8) (mem:x∈Γ.filter (fun x=>wt x=6)):x=H.value s:=by
    obtain ⟨xn,wx⟩:=Finset.mem_filter.mp mem
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp xn
    by_contra ne
    have yne:y.val≠D.markSum:=fun e=>ne (congrArg H.value (Subtype.ext (e.trans sv.symm)))
    have a:Q y=1:=(H.odd_nonsingular_weights hk ev br hi hr empty h Q par lawL lawO y yne).2 wx
    exact zero_ne_one ((Finset.mem_filter.mp hy).2.2.symm.trans a)
  have tws : (Γ.filter (fun x=>wt x=2))=(A.erase s).image H.value:=by
    ext w
    constructor
    · intro k
      obtain ⟨wΓ,ww⟩:=Finset.mem_filter.mp k
      obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp wΓ
      refine Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ww⟩⟩,rfl⟩
      intro e
      subst x
      by_cases a:h=1
      · have t:Q s=1:=qs.trans (if_pos a)
        exact zero_ne_one ((Finset.mem_filter.mp xm).2.2.symm.trans t)
      · have t:wt (H.value s)=6:=ws.trans (if_neg a)
        omega
    · intro k
      obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp k
      obtain ⟨xne,xa⟩:=Finset.mem_erase.mp xm
      have w:wt (H.value x)=2:=(Finset.mem_filter.mp xa).2
      have x0:x≠0:=fun e=>by rw [e,map_zero,show wt (0:Word 8)=0 by decide] at w; omega
      have val:x.val≠D.markSum:=fun k=>xne (Subtype.ext (k.trans sv.symm))
      have q0:Q x=0:=(H.odd_nonsingular_weights hk ev br hi hr empty h Q par lawL lawO x val).1 w
      exact Finset.mem_filter.mpr ⟨(H.singular_frame_mem Q x).mpr ⟨x0,q0⟩,w⟩
  by_cases k:h=1
  · have eq:(Γ.filter (fun x=>wt x=6))=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x a
      have t:wt x=6:=(Finset.mem_filter.mp a).2
      rw [six x a,ws,if_pos k] at t
      omega
    rw [eq,Finset.card_empty,add_zero] at tw
    have ms:s∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ws.trans (if_pos k)⟩
     
    have p:=congrArg Finset.card tws
    rw [Finset.card_image_of_injective _ H.value_inj,Finset.card_erase_of_mem ms] at p
    have r0:0<A.card:=Finset.card_pos.mpr ⟨s,ms⟩
    rw [tw] at p
    have a3:A.card=3:=by omega
    exact ⟨tw.trans (if_pos k).symm,a3⟩
  · have eq:(Γ.filter (fun x=>wt x=6))={H.value s}:=by
      ext x
      rw [Finset.mem_singleton]
      constructor
      · exact six x
      · rintro rfl
        exact Finset.mem_filter.mpr ⟨(H.singular_frame_mem Q s).mpr ⟨nn,qs.trans (if_neg k)⟩,ws.trans (if_neg k)⟩
    rw [eq,Finset.card_singleton] at tw
    have ms:s∉A:=fun a=>by
      have q:wt (H.value s)=2:=(Finset.mem_filter.mp a).2
      rw [ws,if_neg k] at q
      omega
    have p:=congrArg Finset.card tws
    rw [Finset.card_image_of_injective _ H.value_inj,Finset.erase_eq_of_notMem ms] at p
    rw [tw] at p
    have a3:A.card=3:=by omega
    exact ⟨by rw [if_neg k]; exact tw,a3⟩

end Binary57.EightOdd.ModelInput
