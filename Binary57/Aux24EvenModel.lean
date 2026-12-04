import Binary57.Aux24AxialData
import Binary57.Aux24EvenNormal
import Binary57.NineSingularModelOrbit
namespace Binary57.EightEven
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates LocalPrices
open NineSing28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

def evenQ (x:Word 6):F:=anisSum (wittBits x)
def evenFormula (k:Fin 4) (x:Word 6):ℤ:=
  let p:=wittBits x
  (axialWt (axialMu k) (axialNu k) p:ℤ)-2*(evenQ x).val-
    (if p.2=0 then (4:ℤ)*(axialQ k p.1).val else 2)-(if p=(0,1) then 4 else 0)
def evenMarks (k:Fin 4):Finset (Word 6):=
  Finset.univ.filter (fun x=>x≠0∧evenFormula k x=4)

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)}
  (H:EvenChart24 D T L)

include H in
theorem model_even (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (odd:h=5∨h=7) (Q:L→F) (q0:Q 0=0) (degree:degreeLE 2 Q)
    (gauss:(∑ x:L,sign (Q x))=if h=5 then -4 else 4)
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p):
    ∃ k:Fin 4,(k=3↔h=5) ∧ ∃ E:Word 6≃ₗ[F] Word 6,
      (∀ x,D.qBase (E x)=evenQ x) ∧
      ∀ x,D.planeMarkMass (E x)=if x∈evenMarks k then 1 else 0 :=by
  have si:(∑ x:L,sign (Q x))=4∨(∑ x:L,sign (Q x))= -4:=by
    rw [gauss]; split <;> simp
  obtain ⟨P,p⟩:=dual_in_coordinates H Q degree q0 si
    (axis_values H hk ev hi br hr empty Q q0 h lawL lawO)
  let V:XY≃ₗ[F] XY:=(LinearEquiv.refl F Plane).prodCongr P.symm
  let M:=mu H
  let N:Plane→ₗ[F] F:=(nu H).comp P.symm.toLinearMap
  obtain ⟨R⟩:=normalize_axial M N
  let Fm:Layout≃ₗ[F] Layout:=R.E.trans (V.prodCongr (LinearEquiv.refl F Plane))
  let E:Word 6≃ₗ[F] Word 6:=(wittBits.trans Fm).trans H.E
  let J:XY≃ₗ[F] L:=(R.low.trans V).trans H.J
  have jf (x:XY):Q (J x)=axialQ R.kind x:=by
    change Q (H.J ((R.low x).1,P.symm (R.low x).2))=_
    rw [p,P.apply_symm_apply]
    exact R.aux x
  have formula:(∑ x:L,sign (Q x))=(∑ x:XY,sign (axialQ R.kind x)):=by
    rw [←Equiv.sum_comp J.toEquiv (fun y:L=>sign (Q y))]
    change (∑ x:XY,sign (Q (J x)))=_
    simp only [jf]
  rw [axial_gauss,gauss] at formula
  have kk:R.kind=3↔h=5:=by
    constructor
    · intro a
      rw [if_pos a] at formula
      by_contra b
      rw [if_neg b] at formula
      omega
    · intro b
      rw [if_pos b] at formula
      by_contra a
      rw [if_neg a] at formula
      omega
  have q (x:Word 6):D.qBase (E x)=evenQ x:=by
    let w:=R.E (wittBits x)
    change D.qBase (H.E ((w.1.1,P.symm w.1.2),w.2))=_
    rw [H.form,show anis (P.symm w.1.2)=anis w.1.2 from
      (by decide : ∀ a b:Plane,(a=0↔b=0)→anis a=anis b) _ _ P.symm.map_eq_zero_iff]
    exact R.quad _
  have wtE (x:Word 6):wt (T.eval (E x))=axialWt (axialMu R.kind) (axialNu R.kind) (wittBits x):=by
    let w:=R.E (wittBits x)
    change wt (T.eval (H.E ((w.1.1,P.symm w.1.2),w.2)))=_
    rw [H.evalWeight,if_congr P.symm.map_eq_zero_iff rfl rfl]
    exact R.mass _
  have base_mem (w:Layout):H.E w∈L↔w.2=0:=by
    constructor
    · intro h
      obtain ⟨y,r⟩:=H.J.surjective ⟨H.E w,h⟩
      have e:H.E (y,0)=H.E w:=(H.atL y).trans (congrArg Subtype.val r)
      exact congrArg Prod.snd (H.E.injective e).symm
    · intro p
      obtain ⟨a,b⟩:=w
      change b=0 at p
      rw [p,H.atL]
      exact (H.J a).property
  have member (x:Word 6):E x∈L↔(wittBits x).2=0:=by
    change H.E (Fm (wittBits x))∈L↔_
    exact (base_mem _).trans (R.same _)
  have js (x:Word 6) (z:(wittBits x).2=0):E x=(J (wittBits x).1).val:=by
    let p:=wittBits x
    have e:p=(p.1,0):=Prod.ext rfl z
    change H.E (((V.prodCongr (LinearEquiv.refl F Plane)) (R.E p)))=_
    rw [e,R.atLow]
    exact H.atL _
  have s (x:Word 6):E x=D.markSum↔wittBits x=(0,1):=by
    have e:H.E (Fm (0,1))=D.markSum:=by
      have a:Fm (0,1)=(0,1):=by
        change (V.prodCongr (LinearEquiv.refl F Plane)) (R.E (0,1))=_
        rw [R.distinguished]
        exact Prod.ext V.map_zero rfl
      rw [a,H.sAt]
    rw [←e]
    exact H.E.injective.eq_iff.trans Fm.injective.eq_iff
  refine ⟨R.kind,kk,E,q,fun x=>?_⟩
  by_cases nz:x=0
  · rw [nz,map_zero,D.no_origin_mark hr hf]
    simp [evenMarks]
  have t:=D.aux24_recover_marks T L Q h lawL lawO (E x) (E.map_ne_zero_iff.mpr nz)
  have ep:eps h=1:=by rcases odd with rfl|rfl <;> decide
  rw [wtE,q,if_congr (s x) rfl rfl,ep] at t
  have eq:4*D.planeMarkMass (E x)=evenFormula R.kind x:=by
    by_cases z:(wittBits x).2=0
    · have r:(⟨E x,(member x).mpr z⟩:L)=J (wittBits x).1:=Subtype.ext (js x z)
      rw [dif_pos ((member x).mpr z),r,jf] at t
      dsimp only [evenFormula]
      rw [if_pos z]
      by_cases e:wittBits x=(0,1) <;> simp only [e,ite_true,ite_false] at t ⊢ <;> omega
    · rw [dif_neg (fun e=>z ((member x).mp e))] at t
      dsimp only [evenFormula]
      rw [if_neg z]
      by_cases e:wittBits x=(0,1) <;> simp only [e,ite_true,ite_false] at t ⊢ <;> omega
  have member':x∈evenMarks R.kind↔evenFormula R.kind x=4:=by simp [evenMarks,nz]
  rw [if_congr member' rfl rfl]
  rcases D.mark_mass_is_bit hi hr (E x) with a|a
  · rw [a,mul_zero] at eq
    rw [a,if_neg (fun b=>by omega)]
  · rw [a,mul_one] at eq
    rw [a,if_pos eq.symm]

end Binary57.EightEven
