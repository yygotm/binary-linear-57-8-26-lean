import Binary57.ThirteenFiveImage

namespace Binary57.ThirteenFive
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EightOdd
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 750000

variable {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 8)
  (L:Submodule F (Word 6)) (Q:L→F)

theorem eval_rank_five (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (m:D.nConst=13) (ns:D.markSum≠0) (aux:mass (D.auxG 6)=24)
    (dim:Module.finrank F L=4) (deg:degreeLE 2 Q) (qz:Q 0=0) (g:(∑ x:L,sign (Q x))= -4)
    (off:∀ i,D.auxG 6 (T.point i)=0)
    (dn:Module.finrank F T.eval.range=5) (even:∀ x,2∣wt (T.eval x))
    (k:∀ x,T.eval x=0→x=0∨x=D.markSum∧6=6∧x∉L)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ x:L,x.val≠0→(wt (T.eval x.val):ℤ)=
      2*((D.qBase x.val).val:ℤ)+4*(Q x).val+4*D.signedMarks 6 x.val)
    (lawO:∀ x∉L,(wt (T.eval x):ℤ)=2+2*((D.qBase x).val:ℤ)+4*D.signedMarks 6 x):
    ∃ p:Equiv.Perm (Fin 8),
      let A:Word 6→ₗ[F] Word 8:=(Cost.permute p).toLinearMap.comp T.eval
      (∀ x:Word 8,x∈A.range↔fiveSpace x) ∧
      (∀ x:Word 8,x∈(A.comp L.subtype).range↔planeShape x) ∧
        gamma (A.comp L.subtype) Q=canonicalGamma:=by
  obtain ⟨a,b,ck,cnt⟩:=D.thirteen_rank_five_sizes T hk ev br hi hr empty L dn even par lawO
  obtain ⟨p,forms⟩:=normalize T a b ck cnt
  let P:=Cost.permute p
  let A:=P.toLinearMap.comp T.eval
  have range (x:Word 8):x∈A.range↔fiveSpace x:=by
    obtain ⟨y,rfl⟩:=P.surjective x
    exact (show P y∈A.range↔y∈T.eval.range from
      ⟨fun ⟨x,h⟩=>⟨x,P.injective h⟩,fun ⟨x,h⟩=>⟨x,congrArg P h⟩⟩).trans (forms y)
  let V:=A.comp L.subtype
  have inj:Function.Injective V:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    change P (T.eval x.val)=0 at h
    have ez:P (T.eval x.val)=P 0:=h.trans P.map_zero.symm
    exact Subtype.ext ((k x.val (P.injective ez)).resolve_right (fun e=>e.2.2 x.property))
  have dA:Module.finrank F A.range=5:=by
    change Module.finrank F (P.toLinearMap.comp T.eval).range=5
    rw [LinearMap.range_comp,←dn]
    exact (Submodule.equivMapOfInjective P.toLinearMap P.injective T.eval.range).finrank_eq.symm
  have wA (x:Word 6):wt (A x)=wt (T.eval x):=by
    change wt (Cost.permute p (T.eval x))=wt (T.eval x)
    exact permute_weight p (T.eval x)
  obtain ⟨disj,_⟩:=D.aux24_pulled_radical ev hr T.eval even L par
  have zW:maskW∉V.range:=by
    rintro ⟨x,e⟩
    have rad:x.val∈evaluationRadical T.eval:=by
      apply (mem_evaluationRadical T.eval _).mpr
      intro y
      have eq:dot maskW (A y)=0:=((five_radical maskW (by decide)).mpr (Or.inr rfl))
        (A y) ((range (A y)).mp ⟨y,rfl⟩)
      change A x.val=maskW at e
      rw [←permute_dot p (T.eval x.val) (T.eval y)]
      change dot (A x.val) (A y)=0
      rw [e]
      exact eq
    have e0: x.val=0:=Submodule.disjoint_def.mp disj _ rad x.property
    change A x.val=maskW at e
    rw [e0,map_zero] at e
    exact (by decide : (0:Word 8)≠maskW) e
  have max (x:Word 6):wt (T.eval x)≤7:=by
    have limit:wt (T.eval x)≤8:=by unfold wt hammingNorm; exact (Finset.card_le_univ _).trans (by decide)
    have not8:wt (T.eval x)≠8:=fun h=>by
      have e:T.eval x=fullEight:=(by decide +kernel : ∀ w:Word 8,wt w=8→w=fullEight) _ h
      exact (by decide : eps 6≠1) (D.aux24_full_is_sum hk ev hi br hr empty 6 T L even par lawO x e).2.1
    omega
  have sL:D.markSum∉L:=by
    have no:¬Function.Injective T.eval:=fun h=>by
      have z:=LinearMap.finrank_range_of_inj h
      rw [dn,Module.finrank_fin_fun] at z
      omega
    have ne:T.eval.ker≠⊥:=fun e=>no (LinearMap.ker_eq_bot.mp e)
    obtain ⟨y,hy,yn⟩:=(Submodule.ne_bot_iff T.eval.ker).mp ne
    obtain ⟨r,_,notL⟩:=(k y (LinearMap.mem_ker.mp hy)).resolve_left yn
    exact r ▸ notL
  have special (x:L) (b:wt (V x)=2∨wt (V x)=6):
      (wt (V x):ℤ)=2+4*(Q x).val:=by
    have eq:wt (V x)=wt (T.eval x.val):=wA x.val
    have v:=par x.val
    rw [if_pos x.property,add_zero] at v
    have nq:D.qBase x.val=1:=by
      change ((wt (T.eval x.val)/2:ℕ):F)=D.qBase x.val at v
      rw [←eq] at v
      rcases b with t|t <;> rw [t] at v <;> exact v.symm
    have n:x.val≠0:=fun e=>by
      rw [e,map_zero,show wt (0:Word 8)=0 by decide] at eq
      exact b.elim (by omega) (by omega)
    have nes:x.val≠D.markSum:=fun e=>sL (e ▸ x.property)
    have law:=D.aux24_nonsingular_weight hk ev br hi hr empty T L Q 6 lawL lawO x.val n nq
    rw [if_neg nes,dif_pos x.property,add_zero,←eq] at law
    exact law
  have gm (y:L) (w:wt (V y)=2):V y∈gamma V Q:=by
    apply (gamma_iff V inj Q y).mpr
    refine ⟨fun e=>by rw [e,map_zero,show wt (0:Word 8)=0 by decide] at w; omega,?_⟩
    have g0:=special y (Or.inl w)
    exact (Binary60.Low.bitCases _).resolve_right (by intro a; rw [w,a,ZMod.val_one] at g0; omega)
  have gtw (x:Word 8) (h:x∈gamma V Q):wt x=2∨wt x=4:=by
    obtain ⟨y,ym,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨n,q0⟩:=(Finset.mem_filter.mp ym).2
    have cap:wt (V y)≤7:=(wA y.val).trans_le (max y.val)
    have par:2∣wt (V y):=(wA y.val).symm ▸ even y.val
    have nz:wt (V y)≠0:=fun h=>n (inj ((hammingNorm_eq_zero.mp h).trans V.map_zero.symm))
    have no6:wt (V y)≠6:=fun r=>by
      have zz:=special y (Or.inr r)
      rw [r,q0,ZMod.val_zero] at zz
      omega
    omega
  have iv (i:Fin 8):(∑ x:L,if Q x=0 then ((V x i).val:ℤ) else 0)=2:=
    D.aux24_elliptic_incidence hk ev hf br hr 6 m ns aux T L Q dim qz g off lawL lawO (p i)
  have G:=frame_from_map V inj Q dim deg qz g iv
  obtain ⟨r,standard,pl,gr⟩:=image_normal_form A Q inj dim dA range zW G gtw (fun x w=>by
    obtain ⟨y,e⟩:=x.property
    exact e ▸ gm y (e.symm ▸ w))
  let B:Word 6→ₗ[F] Word 8:=(Cost.permute (r.trans p)).toLinearMap.comp T.eval
  have proofRange (x:Word 8):x∈B.range↔fiveSpace x:=by
    obtain ⟨y,rfl⟩:=(Cost.permute r).surjective x
    exact (show Cost.permute r y∈B.range↔y∈A.range from
      ⟨fun ⟨z,e⟩=>⟨z,(Cost.permute r).injective e⟩,fun ⟨z,e⟩=>⟨z,congrArg (Cost.permute r) e⟩⟩).trans (standard y)
  have proofPlane (x:Word 8):x∈(B.comp L.subtype).range↔planeShape x:=by
    obtain ⟨y,rfl⟩:=(Cost.permute r).surjective x
    exact (show Cost.permute r y∈(B.comp L.subtype).range↔y∈V.range from
      ⟨fun ⟨z,e⟩=>⟨z,(Cost.permute r).injective e⟩,fun ⟨z,e⟩=>⟨z,congrArg (Cost.permute r) e⟩⟩).trans (pl y)
  refine ⟨r.trans p,proofRange,proofPlane,?_⟩
  unfold gamma at gr ⊢
  rw [Finset.image_image] at gr
  exact gr

end Binary57.ThirteenFive
