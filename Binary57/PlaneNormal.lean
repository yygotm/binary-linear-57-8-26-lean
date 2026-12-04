import Binary57.QuadraticEquiv
import Binary57.RootPlaneMean
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def planeModel (ell:Bool) (x:Word 6) : F :=
  x 0*x 1+x 2*x 3+x 4*x 5+(if ell then x 4+x 5 else 0)

theorem std6_eval (x y:Word 6) : stdPair 3 0 x y=x 0*y 1+x 1*y 0+(x 2*y 3+x 3*y 2+(x 4*y 5+x 5*y 4+0)) := rfl

theorem model_add (ell:Bool) (x y:Word 6) :
    planeModel ell (x+y)=planeModel ell x+planeModel ell y+stdPair 3 0 x y := by
  rw [std6_eval]; cases ell <;> simp [planeModel] <;> ring

theorem sign_plane (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) :
    4*(∑ x:Word 6,sign (D.qBase x))=2*(delta C:ℤ)-256 := by
  have h:=D.coords.toEquiv.sum_comp (fun x:C=>sign (halfBit x.val))
  rw [Fintype.sum_prod_type,code_sign hk ev] at h
  change (∑ x:Word 6,∑ y:Word 2,sign (halfBit (D.word x y).val))=_ at h
  simp_rw [D.q_descends hk ev ub] at h
  simpa only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 2)=4 by decide,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum] using h

theorem model_coordinates (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (ell:Bool) (branch:delta C=if ell then 112 else 144) :
    ∃ e:Word 6 ≃ₗ[F] Word 6,∀ x,D.qBase (e x)=planeModel ell x := by
  obtain ⟨j,form⟩:=standard_exists 3 _ D.quotientPair (fun x=>alternating ev (D.sectionL x))
    (fun x y=>dot_comm _ _) (D.quotientPair_inj hr) (by rw [Module.finrank_fin_fun])
  let B:DualPair (Word 6):= j.toLinearMap.dualMap.comp (D.quotientPair.comp j.toLinearMap)
  have eq (x y:Word 6) : B x y=stdPair 3 0 x y := form x y
  have ib : Function.Injective B := by
    intro x y eq; apply j.injective; apply D.quotientPair_inj hr
    exact (LinearMap.dualMap_injective_of_surjective (f:=j.toLinearMap) j.surjective) eq
  let Q (x:Word 6) := D.qBase (j x)
  have qadd (x y:Word 6) : Q (x+y)=Q x+Q y+B x y := by
    simp only [Q,qBase,map_add,halfBit_add ev]; exact congrArg (fun t:F => halfBit (D.sectionL (j x)).val+halfBit (D.sectionL (j y)).val+t) (dot_comm _ _)
  have p0 : planeModel ell 0=0 := by cases ell <;> simp [planeModel]
  have gauss : (∑ x:Word 6,sign (planeModel ell x))=(if ell then -8 else 8) := (by decide +kernel : ∀ a:Bool,(∑ x:Word 6,sign (planeModel a x))=(if a then -8 else 8)) ell
  have dg : (∑ x:Word 6,sign (Q x))=∑ u:Word 6,sign (D.qBase u) := Equiv.sum_comp j.toEquiv (fun u:Word 6 => sign (D.qBase u))
  have ub:delta C≠128 := by cases ell <;> simp_all
  have signed:=D.sign_plane hk ev ub
  have same : (∑ x:Word 6,sign (planeModel ell x))=∑ x:Word 6,sign (Q x) := by
    rw [gauss,dg]; cases ell <;> simp_all <;> omega
  obtain ⟨t,law⟩:=refinement_equiv B (fun x=>alternating ev (D.sectionL (j x))) (fun x y=>dot_comm _ _) ib Q (planeModel ell)
    (by simp [Q,qBase,halfBit]) p0 qadd (fun x y=> (model_add ell x y).trans (by rw [eq])) same
    (by rw [←same,gauss]; cases ell <;> decide)
  exact ⟨t.trans j,law⟩
end Binary57.Chart
