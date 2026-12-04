import Binary57.OddPairCounts
import Binary57.ScalarProfiles

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def colour (i:Fin 4):Plane:=![![0,0],![1,0],![0,1],![1,1]] i
theorem colour_inj :Function.Injective colour:=(by decide : ∀ i j:Fin 4,colour i=colour j→i=j)

private theorem decode_label (a b:Word 8) (i:Fin 8):colour (label a b i)=![a i,b i]:=by
  exact (by decide : ∀ a b:F,colour ⟨a.val+2*b.val,by have h:=a.val_lt; have k:=b.val_lt; omega⟩=![a,b]) _ _

def liftColour (p:Equiv.Perm (Fin 3)):Equiv.Perm (Fin 4):=
  (finSuccEquiv 3).trans ((Equiv.optionCongr p).trans (finSuccEquiv 3).symm)

theorem lift_colour_zero (p:Equiv.Perm (Fin 3)):liftColour p 0=0:=by
  simp [liftColour,finSuccEquiv_zero,finSuccEquiv_symm_none]

theorem lift_colour_succ (p:Equiv.Perm (Fin 3)) (i:Fin 3):liftColour p i.succ=(p i).succ:=by
  simp [liftColour,finSuccEquiv_succ,finSuccEquiv_symm_some]

theorem linear_colour (p:Equiv.Perm (Fin 3)):
    ∃ E:Plane≃ₗ[F] Plane,∀ i,E (colour i)=colour (liftColour p i):=by
  let e:=liftColour p
  have n1:colour (e 1)≠0:=fun z=>
    (by decide : (1:Fin 4)≠0) (e.injective (colour_inj (z.trans (show (0:Plane)=colour (e 0) from by rw [lift_colour_zero]; decide))))
  have n2:colour (e 2)≠0:=fun z=>
    (by decide : (2:Fin 4)≠0) (e.injective (colour_inj (z.trans (show (0:Plane)=colour (e 0) from by rw [lift_colour_zero]; decide))))
  have neq:colour (e 1)≠colour (e 2):=fun z=>
    (by decide : (1:Fin 4)≠2) (e.injective (colour_inj z))
  let A:=pairSpan (colour (e 1)) (colour (e 2))
  have ai:=pairSpan_injective _ _ n1 n2 neq
  let B:=LinearEquiv.ofBijective A ⟨ai,Finite.surjective_of_injective ai⟩
  refine ⟨B,fun i=>?_⟩
  fin_cases i
  · change A 0=colour (e 0)
    rw [map_zero,show e 0=0 from lift_colour_zero p]
    decide
  · change (1:F) • colour (e 1)+(0:F) • colour (e 2)=colour (e 1)
    rw [one_smul,zero_smul,add_zero]
  · change (0:F) • colour (e 1)+(1:F) • colour (e 2)=colour (e 2)
    rw [zero_smul,one_smul,zero_add]
  · change (1:F) • colour (e 1)+(1:F) • colour (e 2)=colour (e 3)
    rw [one_smul,one_smul]
    have z:e 3≠0:=fun h=>(by decide : (3:Fin 4)≠0) (e.injective (h.trans (lift_colour_zero p).symm))
    exact (by decide : ∀ i j k:Fin 4,i≠0→j≠0→k≠0→i≠j→i≠k→j≠k→colour i+colour j=colour k)
      (e 1) (e 2) (e 3)
      (fun h=>n1 (h ▸ (by decide : colour 0=0))) (fun h=>n2 (h ▸ (by decide : colour 0=0))) z
      (fun h=>(by decide : (1:Fin 4)≠2) (e.injective h))
      (fun h=>(by decide : (1:Fin 4)≠3) (e.injective h))
      (fun h=>(by decide : (2:Fin 4)≠3) (e.injective h))

def scalePair (a:ℕ×ℕ):ℕ:=16*a.1+a.2

theorem align_counts (a b a' b':Counts) (a0:a 0=a' 0) (b0:b 0=b' 0)
    (cap:∀ i,b i<16 ∧ b' i<16) (perm:(pairs a b).Perm (pairs a' b')):
    ∃ p:Equiv.Perm (Fin 3),∀ i,a (liftColour p i)=a' i∧b (liftColour p i)=b' i:=by
  have h:(List.ofFn (fun i:Fin 3=>scalePair (a i.succ,b i.succ))).Perm
      (List.ofFn (fun i:Fin 3=>scalePair (a' i.succ,b' i.succ))):=by
    exact perm.map scalePair
  obtain ⟨p,law⟩:=Binary57.LocalPrices.reorder_three_sizes
    (fun i:Fin 3=>scalePair (a i.succ,b i.succ))
    (fun i:Fin 3=>scalePair (a' i.succ,b' i.succ)) h
  refine ⟨p,fun i=>?_⟩
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [lift_colour_zero]
    exact ⟨a0,b0⟩
  · rw [lift_colour_succ]
    have e:=law j
    have p1: b (p j).succ<16:=(cap _).1
    have p2: b' j.succ<16:=(cap _).2
    change 16*a (p j).succ+b (p j).succ=16*a' j.succ+b' j.succ at e
    omega

def split35 : Fin 3⊕Fin 5 ≃ Fin 8:=finSumFinEquiv

theorem align_coordinates (a b A B:Word 8) (p:Equiv.Perm (Fin 3))
    (sizes:∀ j,shortCounts a b (liftColour p j)=shortCounts A B j ∧
      longCounts a b (liftColour p j)=longCounts A B j):
    ∃ P:Equiv.Perm (Fin 8),
      Binary57.Cost.permute P firstThree=firstThree ∧
      ∀ i,label a b (P i)=liftColour p (label A B i):=by
  let e:=liftColour p
  have count (k:Fin 4) (n:ℕ) (l:Fin n→Fin 4):
      (Finset.univ.filter (fun i=>e.symm (l i)=k)).card=(Finset.univ.filter (fun i=>l i=e k)).card:=by
    congr 1
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact e.symm_apply_eq
  obtain ⟨g,gp⟩:=Cost.match_labels (fun i:Fin 3=>label A B (shortIndex i))
    (fun i:Fin 3=>e.symm (label a b (shortIndex i))) (fun k=>by rw [count]; exact (sizes k).1.symm)
  obtain ⟨f,fp⟩:=Cost.match_labels (fun i:Fin 5=>label A B (longIndex i))
    (fun i:Fin 5=>e.symm (label a b (longIndex i))) (fun k=>by rw [count]; exact (sizes k).2.symm)
  let P:=split35.symm.trans ((Equiv.sumCongr g f).trans split35)
  have l (i:Fin 3):P (shortIndex i)=shortIndex (g i):=by
    change P (split35 (Sum.inl i))=_
    dsimp only [P,Equiv.trans_apply]
    rw [split35.symm_apply_apply]
    rfl
  have r (i:Fin 5):P (longIndex i)=longIndex (f i):=by
    change P (split35 (Sum.inr i))=_
    dsimp only [P,Equiv.trans_apply]
    rw [split35.symm_apply_apply]
    rfl
  have at1 (i:Fin 3):firstThree (shortIndex i)=1:=by fin_cases i <;> rfl
  have at0 (i:Fin 5):firstThree (longIndex i)=0:=by fin_cases i <;> rfl
  refine ⟨P,funext (fun i=>?_ ),fun i=>?_⟩
  · obtain ⟨v,rfl⟩:=split35.surjective i
    cases v with
    | inl j =>
      change firstThree (P (shortIndex j))=firstThree (shortIndex j)
      rw [l,at1,at1]
    | inr j =>
      change firstThree (P (longIndex j))=firstThree (longIndex j)
      rw [r,at0,at0]
  · obtain ⟨v,rfl⟩:=split35.surjective i
    cases v with
    | inl j =>
      change label a b (P (shortIndex j))=_
      rw [l]
      exact e.symm_apply_eq.mp (gp j)
    | inr j =>
      change label a b (P (longIndex j))=_
      rw [r]
      exact e.symm_apply_eq.mp (fp j)

theorem aligned_checks (a b A B:Word 8) (p:Equiv.Perm (Fin 3)) (P:Equiv.Perm (Fin 8))
    (h:∀ i,label a b (P i)=liftColour p (label A B i)) (x:Word 8):
    twoChecks a b x↔twoChecks A B (Binary57.Cost.permute P x):=by
  obtain ⟨E,e⟩:=linear_colour p
  let v (i:Fin 8):Plane:=colour (label a b i)
  let w (i:Fin 8):Plane:=colour (label A B i)
  have vp (i:Fin 8):v (P i)=E (w i):=(congrArg colour (h i)).trans (e _).symm
  have q : (∑ i:Fin 8,x i • v i)= E (∑ i:Fin 8,(Binary57.Cost.permute P x) i • w i):=by
    rw [←Equiv.sum_comp P (fun i:Fin 8=>x i • v i),map_sum]
    exact Finset.sum_congr rfl (fun i _=>by rw [vp,map_smul]; rfl)
  have rows (a b x:Word 8):
      twoChecks a b x↔(∑ i:Fin 8,x i • colour (label a b i))=0:=by
    have a0:(∑ i:Fin 8,x i • colour (label a b i)) 0=dot a x:=by
      rw [Finset.sum_apply,dot]
      exact Finset.sum_congr rfl (fun i _=>by rw [decode_label]; exact mul_comm _ _)
    have b0:(∑ i:Fin 8,x i • colour (label a b i)) 1=dot b x:=by
      rw [Finset.sum_apply,dot]
      exact Finset.sum_congr rfl (fun i _=>by rw [decode_label]; exact mul_comm _ _)
    rw [twoChecks,←a0,←b0]
    exact (by decide : ∀ x:Plane,(x 0=0∧x 1=0)↔x=0) _
  rw [rows,rows]
  change (∑ i:Fin 8,x i • v i)=0↔_
  rw [q,E.map_eq_zero_iff]

end Binary57.EightOdd
