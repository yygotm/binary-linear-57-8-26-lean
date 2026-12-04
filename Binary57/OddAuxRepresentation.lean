import Binary57.OddAuxRelabel
import Binary57.ScalarFamilyGeometry

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

structure CanonicalInput {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 8)
    (L:Submodule F (Word 6)) (a b:Word 8) where
  E:Word 6≃ₗ[F] Word 6
  perm:Equiv.Perm (Fin 8)
  eval:∀ x,Binary57.Cost.permute perm (T.eval (E x))=blockEmbed x
  inside:∀ x,E x∈L↔twoChecks a b (blockEmbed x)

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)}

namespace CanonicalInput
variable {a b:Word 8} (H:CanonicalInput T L a b)

noncomputable def value : L→ₗ[F] Word 8:=
  (Binary57.Cost.permute H.perm).toLinearMap.comp (T.eval.comp L.subtype)

theorem value_at (x:Word 6) (h:twoChecks a b (blockEmbed x)):
    H.value ⟨H.E x,(H.inside x).mpr h⟩=blockEmbed x:=H.eval x

theorem value_inj : Function.Injective H.value:=by
  intro x y e
  obtain ⟨u,hu⟩:=H.E.surjective x.val
  obtain ⟨v,hv⟩:=H.E.surjective y.val
  have p:H.value x=blockEmbed u:=by
    change Binary57.Cost.permute H.perm (T.eval x.val)=_
    rw [←hu,H.eval]
  have q:H.value y=blockEmbed v:=by
    change Binary57.Cost.permute H.perm (T.eval y.val)=_
    rw [←hv,H.eval]
  rw [p,q] at e
  exact Subtype.ext (hu.symm.trans ((congrArg H.E (blockEmbed_inj e)).trans hv))

theorem value_weight (x:L):wt (H.value x)=wt (T.eval x.val):=by
  change wt (Binary57.Cost.permute H.perm (T.eval x.val))=wt (T.eval x.val)
  exact permute_weight _ _

theorem value_mem (x:Word 8):x∈H.value.range↔oddSpace a b x:=by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,e⟩:=H.E.surjective y.val
    have k:H.value y=blockEmbed z:=by
      change Binary57.Cost.permute H.perm (T.eval y.val)=_
      rw [←e,H.eval]
    rw [k]
    obtain ⟨a0,b0⟩:dot firstThree (blockEmbed z)=0∧dot fullEight (blockEmbed z)=0:=
      (block_range _).mp ⟨z,rfl⟩
    exact ⟨a0,b0,(H.inside z).mp (e.symm ▸ y.property)⟩
  · rintro ⟨a0,b0,c⟩
    obtain ⟨y,rfl⟩:=(block_range _).mpr ⟨a0,b0⟩
    exact ⟨⟨H.E y,(H.inside y).mpr c⟩,H.eval y⟩

theorem relabel {A B:Word 8} (p:Equiv.Perm (Fin 8))
    (fix:Binary57.Cost.permute p firstThree=firstThree)
    (transport:∀ x,twoChecks a b x↔twoChecks A B (Binary57.Cost.permute p x)):
    ∃ K:CanonicalInput T L A B,∀ x:L,K.value x=Binary57.Cost.permute p (H.value x):=by
  let P:=Binary57.Cost.permute p
  let R:Word 6→ₗ[F] Word 8:=P.toLinearMap.comp blockEmbed
  have first (y:Word 8):dot firstThree (P y)=dot firstThree y:=by
    have e:=permute_dot p firstThree y
    rwa [fix] at e
  have full (y:Word 8):dot fullEight (P y)=dot fullEight y:=permute_dot p fullEight y
  have range:R.range=blockEmbed.range:=by
    ext x
    obtain ⟨y,rfl⟩:=P.surjective x
    rw [block_range,first,full,←block_range]
    exact ⟨fun ⟨z,e⟩=>⟨z,P.injective e⟩,fun ⟨z,e⟩=>⟨z,congrArg P e⟩⟩
  obtain ⟨E,align⟩:=choose_coordinates R blockEmbed (P.injective.comp blockEmbed_inj) blockEmbed_inj range
  let J:=E.trans H.E
  let p':=p.trans H.perm
  have e (x:Word 6):Binary57.Cost.permute p' (T.eval (J x))=blockEmbed x:=by
    change P (Binary57.Cost.permute H.perm (T.eval (H.E (E x))))=_
    rw [H.eval]
    exact align x
  have m (x:Word 6):J x∈L↔twoChecks A B (blockEmbed x):=by
    change H.E (E x)∈L↔_
    rw [H.inside,transport]
    exact iff_of_eq (congrArg (twoChecks A B) (align x))
  exact ⟨⟨J,p',e,m⟩,fun _=>rfl⟩

end CanonicalInput

theorem ModelInput.normalized_labels (H:ModelInput T L) (A B:Word 8)
    (a0:shortCounts (blockEmbed H.u) (blockEmbed H.v) 0=shortCounts A B 0)
    (b0:longCounts (blockEmbed H.u) (blockEmbed H.v) 0=longCounts A B 0)
    (p:(pairs (shortCounts (blockEmbed H.u) (blockEmbed H.v))
        (longCounts (blockEmbed H.u) (blockEmbed H.v))).Perm (pairs (shortCounts A B) (longCounts A B))):
    ∃ (K:CanonicalInput T L A B) (e:Equiv.Perm (Fin 8)),∀ x:L,K.value x=Binary57.Cost.permute e (H.value x):=by
  have cap (a b:Word 8) (i:Fin 4):longCounts a b i<16:=
    lt_of_le_of_lt (Finset.card_filter_le _ _) (by decide)
  obtain ⟨g,s⟩:=align_counts _ _ _ _ a0 b0 (fun i=>⟨cap _ _ i,cap _ _ i⟩) p
  obtain ⟨e,fix,labels⟩:=align_coordinates _ _ A B g s
  let J:CanonicalInput T L (blockEmbed H.u) (blockEmbed H.v):=⟨H.E,H.perm,H.eval,H.inside⟩
  obtain ⟨K,h⟩:=J.relabel e fix (aligned_checks _ _ _ _ g e labels)
  exact ⟨K,e,h⟩

def oddQ (a b:Word 8) (x:Word 6):F:=
  bForm x+(if twoChecks a b (blockEmbed x) then 0 else 1)

def oddFormula (a b:Word 8) (aux:Finset (Word 8)) (s:Word 8) (positive subtract:Bool)
    (x:Word 6):ℤ:=
  let p:=blockEmbed x
  (wt p:ℤ)-2*(oddQ a b x).val-
    (if twoChecks a b p then (if (p∈aux↔positive=true) then 4 else 0) else 2)-
    (if p=s then (if subtract then 4 else -4) else 0)

def oddMarks (a b:Word 8) (aux:Finset (Word 8)) (s:Word 8) (positive subtract:Bool):Finset (Word 6):=
  Finset.univ.filter (fun x=>x≠0∧oddFormula a b aux s positive subtract x=4)

theorem CanonicalInput.model_marks {a b:Word 8} (K:CanonicalInput T L a b)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=2) (h:ℕ) (Q:L→F)
    (aux:Finset (Word 8)) (s:L) (sv:s.val=D.markSum) (positive subtract:Bool)
    (ep:eps h=if subtract then 1 else -1)
    (origin:∀ x:L,Q x=1↔(K.value x∈aux↔positive=true))
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p):
    (∀ x,D.qBase (K.E x)=oddQ a b x) ∧
    ∀ x,D.planeMarkMass (K.E x)=if x∈oddMarks a b aux (K.value s) positive subtract then 1 else 0:=by
  have w (x:Word 6):wt (T.eval (K.E x))=wt (blockEmbed x):=by rw [←K.eval,permute_weight]
  have q (x:Word 6):D.qBase (K.E x)=oddQ a b x:=by
    have e:=par (K.E x)
    change halfBit (T.eval (K.E x))=D.qBase (K.E x)+_ at e
    rw [show halfBit (T.eval (K.E x))=bForm x from congrArg (fun c:ℕ=>((c/2:ℕ):F)) (w x),
      if_congr (K.inside x) rfl rfl] at e
    exact (by decide : ∀ a b c:F,a=b+c→b=a+c) _ _ _ e
  refine ⟨q,fun x=>?_⟩
  by_cases x0:x=0
  · rw [x0,map_zero,D.no_origin_mark hr hf]
    simp [oddMarks]
  have eq:K.E x=D.markSum↔blockEmbed x=K.value s:=by
    constructor
    · intro e
      rw [←K.eval]
      exact congrArg (fun z=>Binary57.Cost.permute K.perm (T.eval z)) (e.trans sv.symm)
    · intro e
      have p:twoChecks a b (blockEmbed x):=((K.value_mem _).mp ⟨s,e.symm⟩).2.2
      have r:K.value ⟨K.E x,(K.inside x).mpr p⟩=K.value s:=(K.value_at x p).trans e
      exact (congrArg Subtype.val (K.value_inj r)).trans sv
  have t:=D.aux24_recover_marks T L Q h lawL lawO (K.E x) (K.E.map_ne_zero_iff.mpr x0)
  rw [w,q,if_congr eq rfl rfl,ep] at t
  have e:4*D.planeMarkMass (K.E x)=oddFormula a b aux (K.value s) positive subtract x:=by
    dsimp only [oddFormula]
    by_cases p:twoChecks a b (blockEmbed x)
    · let y:L:=⟨K.E x,(K.inside x).mpr p⟩
      have v:K.value y=blockEmbed x:=K.value_at x p
      have o:=origin y
      rw [v] at o
      rw [dif_pos y.property] at t
      rw [if_pos p]
      rcases Binary60.Low.bitCases (Q y) with y0|y1
      · rw [show Q ⟨K.E x,y.property⟩=0 from y0,ZMod.val_zero] at t
        rw [if_neg (fun e=>zero_ne_one (y0.symm.trans (o.mpr e)))]
        by_cases e:blockEmbed x=K.value s <;> cases subtract <;>
          simp only [e,ite_true,ite_false,Bool.false_eq_true] at t ⊢ <;> omega
      · rw [show Q ⟨K.E x,y.property⟩=1 from y1,ZMod.val_one] at t
        rw [if_pos (o.mp y1)]
        by_cases e:blockEmbed x=K.value s <;> cases subtract <;>
          simp only [e,ite_true,ite_false,Bool.false_eq_true] at t ⊢ <;> omega
    · rw [dif_neg (fun r=>p ((K.inside x).mp r))] at t
      rw [if_neg p]
      by_cases e:blockEmbed x=K.value s <;> cases subtract <;>
        simp only [e,ite_true,ite_false,Bool.false_eq_true] at t ⊢ <;> omega
  have mem:x∈oddMarks a b aux (K.value s) positive subtract↔oddFormula a b aux (K.value s) positive subtract x=4:=by
    simp [oddMarks,x0]
  rw [if_congr mem rfl rfl]
  rcases D.mark_mass_is_bit hi hr (K.E x) with a|a
  · rw [a,mul_zero] at e
    rw [a,if_neg (fun r=>by omega)]
  · rw [a,mul_one] at e
    rw [a,if_pos e.symm]

end Binary57.EightOdd
