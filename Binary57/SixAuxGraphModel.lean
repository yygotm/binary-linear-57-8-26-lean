import Binary57.SixAuxGraphNormal
import Binary57.GraphPointOrbit
import Binary57.ScalarFamilyGeometry
namespace Binary57.Chart.Graph28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates PairNormal LocalPrices
open NineSing28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

def marks (i:Fin 3):Finset (Word 6) :=
  Finset.univ.filter (fun x=> (selected x ∧ x≠seed i) ∨ (¬selected x ∧ x=seed i))

private theorem if_one_iff (P Q:Prop) [Decidable P] [Decidable Q]
    (e:(if P then (1:ℤ) else 0)=(if Q then 1 else 0)):P↔Q :=by
  by_cases p:P <;> by_cases q:Q <;> simp [p,q] at e ⊢

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixGrid28 D T)

include H in
theorem graph_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (hcase:h=5 ∨ h=6) (m:D.nConst=2*h+1) (ns:D.markSum≠0)
    (s:D.qBase D.markSum=0) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x) :
    ∃ (i:Fin 3) (E:Word 6≃ₗ[F] Word 6), (i=0↔h=5) ∧ E (seed i)=D.markSum ∧
      (∀ x,D.qBase (E x)=fixedForm x) ∧
      ∀ x,D.planeMarkMass (E x)=if x∈marks i then 1 else 0 := by
  have bits:=D.signed_marks_bit hk hd ev hf hi br hr empty h (by omega) (by omega) m ns s
  have d:=H.grid_perpendicular_count hr hf h m ns Q law bits
  have three:((Finset.univ.filter (fun w:Plane=>grid (H.Q (0,w)))).card)=3:=by
    rcases hcase with r|r <;> rw [r] at d <;> omega
  obtain ⟨R,qr,absent,w⟩:=H.graph_normal three
  let E:=wittBits.trans R
  have form (x:Word 6):D.qBase (E x)=fixedForm x:=qr _
  have selection (x:Word 6):D.signedMarks h (E x)=if selected x then 1 else 0:=by
    rw [D.auxiliary28_selected T Q (by decide) hr hf h ns law bits,form]
    have no:wt (T.eval (E x))≠6:=absent (wittBits x)
    have eq:wt (T.eval (E x))=4↔(wittBits x).2≠0 ∧ (wittBits x).2≠(wittBits x).1.2:=
      w (wittBits x).1.1 (wittBits x).1.2 (wittBits x).2
    simp only [no,false_or,eq,selected]
    exact if_congr and_comm rfl rfl
  let y:=E.symm D.markSum
  have ey:E y=D.markSum:=E.apply_symm_apply _
  have nz:y≠0:=by intro e; rw [e,map_zero] at ey; exact ns ey.symm
  have qy:fixedForm y=0:=by rw [←form,ey,s]
  have marked:=D.mark_sum_membership hk hd ev hf hi br hr empty h (by omega) (by omega) m ns s
  have sign:D.signedMarks h D.markSum=if h=5 then 1 else 0:=by
    rw [signedMarks,marked,atom,if_pos rfl]
    rcases hcase with z|z <;> rw [z] <;> decide
  have iff:selected y↔h=5:=by
    have eq:=selection y
    rw [ey,sign] at eq
    exact if_one_iff _ _ eq.symm
  have x:∃ i:Fin 3,(i=0↔h=5) ∧ (path i y).isSome=true := by
    by_cases e:h=5
    · exact ⟨0,by simp [e],path_inside y (iff.mpr e)⟩
    · rcases path_outside y nz qy (mt iff.mp e) with a|b
      · exact ⟨1,by simp [e],a⟩
      · exact ⟨2,by simp [e],b⟩
  obtain ⟨i,ih,hit⟩:=x
  obtain ⟨A,qa,pa,ea⟩:=point_transport i y hit
  let B:=A.trans E
  have bs:B (seed i)=D.markSum:=(congrArg E ea).trans ey
  have sel (x:Word 6):D.signedMarks h (B x)=if selected x then 1 else 0:=
    (selection (A x)).trans (if_congr (pa x) rfl rfl)
  refine ⟨i,B,ih,bs,fun x=>(form (A x)).trans (qa x),fun x=>?_⟩
  by_cases eq:x=seed i
  · subst x
    have f:=sel (seed i)
    rw [bs,sign] at f
    have si:selected (seed i) ↔ h=5:=by
      exact if_one_iff _ _ f.symm
    rw [bs,marked]
    simp only [marks,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,not_true_eq_false,
      and_false,or_false,false_or,and_true,si]
    rcases hcase with z|z <;> rw [z] <;> decide
  · have f:=sel x
    rw [signedMarks,atom,if_neg (fun p=>eq (B.injective (p.trans bs.symm))),mul_zero,add_zero] at f
    simpa [marks,eq] using f

end Binary57.Chart.Graph28
