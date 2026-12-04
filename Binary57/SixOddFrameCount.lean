import Binary57.SixOddSection
import Binary57.AxesFrame
namespace Binary57.Chart.OddSixCoordinates
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic NineQuotient28 ExcessEvaluation
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2350000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} {b:Bool}
  (H:OddSixCoordinates D T b)

def isHigh (y:Word 6):Prop:=wt y=4
instance (y:Word 6):Decidable (isHigh y):=by unfold isHigh; infer_instance

def highCount (three:Bool):ℕ:=if three then 9 else 5

theorem high_cuts : ∀ three:Bool, ((Finset.univ:Finset (Word 6)).filter
    (fun y=>y∈oddCuts three ∧ isHigh y)).card=highCount three :=by decide +kernel

private theorem word_in_cuts : ∀ three:Bool,∀ y:Word 6,y∈oddCuts three→
    wt y=0 ∨ wt y=2 ∨ wt y=4:=by decide +kernel

private theorem local_weights : ∀ y:Word 6, (wt y=0∨wt y=2∨wt y=4)→∀ b:Bool,∀ q:F,
    (∑ p:Word 2,if oddRoot b p+q=0 ∧ 4≤wt (y+p 1 • (1:Word 6)) then (1:ℤ) else 0)=
      if b then (if isHigh y then 1 else 2*(if q=0 then 1 else 0)) else
        (if isHigh y then 2*(if q=0 then 1 else 0) else 1) :=by decide +kernel

theorem frame_high_count (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (m:D.nConst=2*h+1) (s:D.qBase D.markSum=1) (Q:Word 6→F) (par:∀ x,2∣wt (T.eval x))
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x):
    let k:ℤ:=(ellipticFrame.filter (fun w=>isHigh (H.J w).val)).card
    (2*h+1:ℤ)=if b then (highCount H.three:ℤ)+2*(6-k) else 16-(highCount H.three:ℤ)+2*k :=by
  let L (w:Word 4):Word 6:=(H.J w).val
  let A:Finset (Word 4):=Finset.univ.filter (fun w=>isHigh (L w))
  have eq:A.card=highCount H.three:=by
    let e:Word 4↪Word 6:=⟨L,fun x y h=>H.J.injective (Subtype.ext h)⟩
    have s:A.map e=Finset.univ.filter (fun y=>y∈oddCuts H.three ∧ isHigh y):=by
      ext y
      simp only [A,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨w,hw,h⟩
        change L w=y at h
        exact h ▸ ⟨(H.J w).property,hw⟩
      · rintro ⟨mem,hw⟩
        obtain ⟨a,v⟩:=H.J.surjective ⟨y,mem⟩
        have v':L a=y:=congrArg Subtype.val v
        exact ⟨a,v'.symm ▸ hw,v'⟩
    rw [←Finset.card_map e,s,high_cuts]
  have nzero:¬isHigh (L 0):=by
    change ¬isHigh (H.J 0).val
    rw [map_zero,Submodule.coe_zero]
    decide
  have mark (p:Word 2) (w:Word 4):D.planeMarkMass (H.E (p,w))=
      if oddRoot b p+ell4 w=0 ∧ 4≤wt (L w+p 1 • (1:Word 6)) then 1 else 0:=by
    rw [D.six_aux_nonsing_selection hk ev hf hi br hr empty h s T Q par law,H.form,
      ←coordinate_permute_wt H.perm,H.valLaw]
  have tot:(∑ x:Word 6,D.planeMarkMass x)=(2*h+1:ℤ):=by
    rw [D.mark_mass_total,m,Nat.cast_add,Nat.cast_mul]
    rfl
  have z:=Equiv.sum_comp H.E.toEquiv D.planeMarkMass
  rw [Fintype.sum_prod_type,tot] at z
  change (∑ p:Word 2,∑ w:Word 4,D.planeMarkMass (H.E (p,w)))=_ at z
  rw [Finset.sum_comm] at z
  have row (w:Word 4):
      (∑ p:Word 2,D.planeMarkMass (H.E (p,w)))=
      if b then (if isHigh (L w) then 1 else 2*(if ell4 w=0 then 1 else 0)) else
        (if isHigh (L w) then 2*(if ell4 w=0 then 1 else 0) else 1):=by
    simp only [mark]
    exact local_weights _ (word_in_cuts _ _ (H.J w).property) b (ell4 w)
  simp only [row] at z
  let k:Finset (Word 4):=ellipticFrame.filter (fun w=>isHigh (L w))
  have qual0 (w:Word 4):isHigh (L w)∧ell4 w=0↔w∈k:=by
    simp only [k,ellipticFrame,Finset.mem_filter,Finset.mem_univ,true_and]
    have no':isHigh (L w)→w≠0:=fun q z=>nzero (z ▸ q)
    tauto
  have total (w:Word 4):
      (if ell4 w=0 then (1:ℤ) else 0)=(if w=0 then 1 else 0)+(if w∈ellipticFrame then 1 else 0) :=by
    by_cases h:w=0
    · subst w; decide
    · simp [ellipticFrame,h]
  have allq:(∑ w:Word 4,if ell4 w=0 then (1:ℤ) else 0)=6:=by decide +kernel
  have aSum:(∑ w:Word 4,if isHigh (L w) then (1:ℤ) else 0)=highCount H.three:=by
    rw [←Finset.sum_filter,show Finset.univ.filter (fun w=>isHigh (L w))=A from rfl]
    simp [eq]
  have kSum:(∑ w:Word 4,if w∈k then (1:ℤ) else 0)=k.card:=by simp
  have cardinal:(∑ w:Word 4,1:ℤ)=16:=by decide
  have unpack (w:Word 4):
      (if isHigh (L w) then (1:ℤ) else 2*(if ell4 w=0 then 1 else 0))=
        (if isHigh (L w) then 1 else 0)+
        2*((if ell4 w=0 then 1 else 0)-(if w∈k then 1 else 0)):=by
    by_cases a:isHigh (L w) <;> by_cases f:ell4 w=0 <;> simp [←qual0,a,f]
  have unpack' (w:Word 4):
      (if isHigh (L w) then 2*(if ell4 w=0 then (1:ℤ) else 0) else 1)=
        1-(if isHigh (L w) then 1 else 0)+2*(if w∈k then 1 else 0):=by
    by_cases a:isHigh (L w) <;> by_cases f:ell4 w=0 <;> simp [←qual0,a,f]
  change _=if b then (highCount H.three:ℤ)+2*(6-(k.card:ℤ)) else
      16-(highCount H.three:ℤ)+2*(k.card:ℤ)
  cases b
  · simp only [Bool.false_eq_true,ite_false,unpack',Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ←Finset.mul_sum,cardinal,aSum,kSum] at z ⊢
    exact z.symm
  · simp only [ite_true,unpack,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,aSum,allq,kSum] at z ⊢
    omega

end Binary57.Chart.OddSixCoordinates
