import Binary57.SixOddOneBlock
import Binary57.SixOddTwoBlock
import Binary57.ScalarFamilyGeometry
import Binary57.NineAux28SingularModels
namespace Binary57.Chart.OddSixCoordinates
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation NineQuotient28 LocalPrices
open NineSing28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2480000

def oddAxisChange (kernelSum:Bool) : Word 2≃ₗ[F] Word 2:=
  if kernelSum then LinearEquiv.refl _ _ else {
    toFun:=fun r=>![r 0+r 1,r 1]
    invFun:=fun r=>![r 0+r 1,r 1]
    left_inv:=by decide
    right_inv:=by decide
    map_add':=by decide
    map_smul':=by decide }

theorem odd_axis_change : ∀ b:Bool,∀ p:Word 2,
    (oddAxisChange b p) 1=p 1 ∧
    oddRoot b (oddAxisChange b p)=(if p=(if b then unit 2 0 else unit 2 1) then 1 else 0):=by decide +kernel

def modelQ (h:Fin 3) (three:Bool) (x:Word 6):F:=
  let p:=splitFourTwo x
  (if p.1=(if decide (h=1) then unit 2 0 else unit 2 1) then 1 else 0)+
    if three then qTwo (decide (h≠0)) p.2 else qOne (decide (h=0)) p.2

def modelEval (three:Bool) (x:Word 6):Word 6:=
  let p:=splitFourTwo x
  (if three then padTwo p.2 else padTail p.2)+p.1 1 • (1:Word 6)

def modelMarks (h:Fin 3) (three:Bool):Finset (Word 6):=
  Finset.univ.filter (fun x=>modelQ h three x=0∧4≤wt (modelEval three x))

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6}

theorem normal_model (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:Fin 3) (m:D.nConst=2*(5+h.val)+1) (s:D.qBase D.markSum=1) (ns:D.markSum≠0)
    (Q:Word 6→F) (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks (5+h.val) x):
    ∃ three:Bool,∃ E:Word 6≃ₗ[F] Word 6,
      (∀ x,D.qBase (E x)=modelQ h three x) ∧
      (∀ x,D.planeMarkMass (E x)=if x∈modelMarks h three then 1 else 0) :=by
  let b:=decide (5+h.val=6)
  obtain ⟨H⟩:=D.rank_five_nonsing_chart hk ev hf hi br hr empty (5+h.val) (by omega) s ns T Q par dim law
  have hb:b=decide (h=1):=(by decide : ∀ h:Fin 3,decide (5+h.val=6)=decide (h=1)) h
  have ct:=H.frame_high_count hk ev hf hi br hr empty (5+h.val) m s Q par law
  let k:ℕ:=(ellipticFrame.filter (fun w=>isHigh (H.J w).val)).card
  change (2*(5+h.val)+1:ℤ)=if b then (highCount H.three:ℤ)+2*(6-(k:ℤ)) else
    16-(highCount H.three:ℤ)+2*(k:ℤ) at ct
  rw [hb] at ct
  have calculate : ∀ h:Fin 3,∀ t:Bool,∀ k:Fin 6,
      (2*(5+h.val)+1:ℤ)=(if decide (h=1) then (highCount t:ℤ)+2*(6-(k.val:ℤ)) else
        16-(highCount t:ℤ)+2*(k.val:ℤ))→
      k.val=(if t then (if h≠0 then 4 else 2) else (if h=0 then 0 else 2)) :=by decide +kernel
  have cap:k≤5:=(Finset.card_filter_le _ _).trans (le_of_eq elliptic_frame_card)
  have k0:=calculate h H.three ⟨k,by omega⟩ ct
  obtain ⟨B,bq,bw⟩:∃ B:Word 4≃ₗ[F] Word 4,
      (∀ w,ell4 (B w)=(if H.three then qTwo (decide (h≠0)) w else qOne (decide (h=0)) w)) ∧
      (∀ p w,wt (T.eval (H.E (p,B w)))=
        wt ((if H.three then padTwo w else padTail w)+p 1 • (1:Word 6))) :=by
    cases e:H.three
    · have c:k=(if decide (h=0) then 0 else 2):=by simpa only [e,Bool.false_eq_true,ite_false,decide_eq_true_eq] using k0
      obtain ⟨B,f,w⟩:=H.canon_one e (decide (h=0)) c
      exact ⟨B,f,w⟩
    · have c:k=(if decide (h≠0) then 4 else 2):=by simpa only [e,ite_true,decide_eq_true_eq] using k0
      obtain ⟨B,f,w⟩:=H.canon_two e (decide (h≠0)) c
      exact ⟨B,f,w⟩
  let E:=splitFourTwo.trans (((oddAxisChange b).prodCongr B).trans H.E)
  have q (x:Word 6):D.qBase (E x)=modelQ h H.three x:=by
    let p:=splitFourTwo x
    change D.qBase (H.E (oddAxisChange b p.1,B p.2))=_
    rw [H.form,bq,(odd_axis_change b p.1).2,hb]
    rfl
  have w (x:Word 6):wt (T.eval (E x))=wt (modelEval H.three x):=by
    let p:=splitFourTwo x
    change wt (T.eval (H.E (oddAxisChange b p.1,B p.2)))=_
    rw [bw,(odd_axis_change b p.1).1]
    rfl
  refine ⟨H.three,E,q,fun x=>?_⟩
  rw [D.six_aux_nonsing_selection hk ev hf hi br hr empty _ s T Q par law,q,w]
  simp only [modelMarks,Finset.mem_filter,Finset.mem_univ,true_and]

end Binary57.Chart.OddSixCoordinates
