import Binary57.AxesPointOrbit
import Binary57.ScalarFamilyGeometry
namespace Binary57.Chart.Axes28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates PairNormal LocalPrices
open NineSing28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2250000

def marks (i:Fin 2):Finset (Word 6) :=
  Finset.univ.filter (fun x=>selected x ∧ x≠seed i)

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixGrid28 D T)

include H in
theorem axes_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=15) (ns:D.markSum≠0) (s:D.qBase D.markSum=0) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 7 x) :
    ∃ (i:Fin 2) (E:Word 6≃ₗ[F] Word 6), E (seed i)=D.markSum ∧
      (∀ x,D.qBase (E x)=fixedForm x) ∧
      ∀ x,D.planeMarkMass (E x)=if x∈marks i then 1 else 0 := by
  have bits:=D.signed_marks_bit hk hd ev hf hi br hr empty 7 (by decide) (by decide) m ns s
  have d:=H.grid_perpendicular_count hr hf 7 m ns Q law bits
  have one:((Finset.univ.filter (fun w:Plane=>grid (H.Q (0,w)))).card)=1:=by omega
  obtain ⟨R,qr,absent,w⟩:=H.axes_normal one
  let E:=wittBits.trans R
  have form (x:Word 6):D.qBase (E x)=fixedForm x:=qr _
  have selection (x:Word 6):D.signedMarks 7 (E x)=if selected x then 1 else 0:=by
    rw [D.auxiliary28_selected T Q (by decide) hr hf 7 ns law bits,form]
    have no:wt (T.eval (E x))≠6:=absent (wittBits x)
    have eq:wt (T.eval (E x))=4↔grid (SixGrid28.axesCoordinates ((wittBits x).1.2,(wittBits x).2)):=
      w (wittBits x).1.1 (wittBits x).1.2 (wittBits x).2
    apply if_congr _ rfl rfl
    exact (or_iff_right no).trans ((and_congr eq Iff.rfl).trans and_comm)
  let y:=E.symm D.markSum
  have ey:E y=D.markSum:=E.apply_symm_apply _
  have marked:D.planeMarkMass D.markSum=0:=D.mark_sum_membership hk hd ev hf hi br hr empty 7 (by decide) (by decide) m ns s
  have sign:D.signedMarks 7 D.markSum=1:=by
    rw [signedMarks,marked,atom,if_pos rfl]
    decide
  have iny:selected y:=by
    have p:=selection y
    rw [ey,sign] at p
    by_contra no
    rw [if_neg no] at p
    exact one_ne_zero p
  obtain ⟨i,A,qa,pa,ea⟩:=point_transport y iny
  let B:=A.trans E
  have bs:B (seed i)=D.markSum:=(congrArg E ea).trans ey
  refine ⟨i,B,bs,fun x=>(form (A x)).trans (qa x),fun x=>?_⟩
  by_cases eq:x=seed i
  · subst x
    rw [bs,marked]
    simp [marks]
  · have f:(D.signedMarks 7 (B x))=if selected x then 1 else 0:=
      (selection (A x)).trans (if_congr (pa x) rfl rfl)
    rw [signedMarks,atom,if_neg (fun p=>eq (B.injective (p.trans bs.symm))),mul_zero,add_zero] at f
    simpa [marks,eq] using f

end Binary57.Chart.Axes28
