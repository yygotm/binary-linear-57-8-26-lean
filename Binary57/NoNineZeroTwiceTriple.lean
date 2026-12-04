import Binary57.NineZeroTripleGauge
import Binary57.NineZeroModelGeometry
import Binary57.NineZeroModel0Checks
import Binary57.NineZeroModel1Checks
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates PairNormal
open Binary57.LocalPrices.EvenAux
open NineChart Chart.NineSing28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2850000

def swapPlane:Plane≃ₗ[F] Plane where
  toFun:=WittCoordinates.row
  invFun:=WittCoordinates.row
  left_inv:=by decide
  right_inv:=by decide
  map_add' :=by decide
  map_smul' :=by decide

def tripleBits:Word 6≃ₗ[F] Space:=
  wittBits.trans (((LinearEquiv.refl F Plane).prodCongr swapPlane).prodCongr (LinearEquiv.refl F Plane))

def qTriple (x:Word 6):F:=WittCoordinates.form (tripleBits x)

def fixedTriple (one:Bool):Finset (Word 6):=
  (tripleCandidate one 0 0).map tripleBits.symm.toEquiv.toEmbedding

theorem model_zero :
    (∀ x:Word 6,(qTriple x).val=M0.data.quad x) ∧
    (∀ x≠0,M0.data.height x=geometricNine qTriple (fixedTriple false) x):=by decide +kernel

theorem model_one :
    (∀ x:Word 6,(qTriple x).val=M1.data.quad x) ∧
    (∀ x≠0,M1.data.height x=geometricNine qTriple (fixedTriple true) x):=by decide +kernel

theorem no_twice_triple {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9}
    (H:NineChart D m) (small:H.kind=0∨H.kind=1)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) : False :=by
  obtain ⟨W⟩:=H.triple_witt hk ev hf hi br hr empty small
  obtain ⟨G⟩:=triple_aligned W hk hd ev br hr
  obtain ⟨J⟩:=two_triples_witt G ev hr
  obtain ⟨a,b,positions⟩:=J.triangle_coefficients hk ev br hr empty hi
  let one:=decide (H.kind=1)
  obtain ⟨A,qA,Z⟩:=canonical_triangle one a b
  let E:=(tripleBits.trans A).trans J.E
  have q (x:Word 6):D.qBase (E x)=qTriple x:=(J.form (A (tripleBits x))).trans (qA _)
  have eq (x:Word 6):D.planeMarkMass (E x)=if x∈fixedTriple one then 1 else 0:=by
    rw [D.mark_mass_indicator hi hr,marked_image H]
    apply if_congr _ rfl rfl
    have inside (p:Space):A p∈Finset.univ.image J.position↔p∈tripleCandidate one 0 0:=by
      rw [positions,←Z]
      simp
    have m0 (p:Space):J.E p∈Finset.univ.image H.mark↔p∈Finset.univ.image J.position:=by
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨i,e⟩
        exact ⟨i,(congrArg J.E.symm e).trans (J.E.symm_apply_apply p)⟩
      · rintro ⟨i,e⟩
        exact ⟨i,(J.E.apply_symm_apply (H.mark i)).symm.trans (congrArg J.E e)⟩
    change J.E (A (tripleBits x))∈Finset.univ.image H.mark↔x∈fixedTriple one
    rw [m0,inside]
    simp [fixedTriple]
  have V0:Verified M0.data:=⟨M0.rows,M0.free,M0.zero,M0.allHits,M0.shape,M0.allPrices⟩
  have V1:Verified M1.data:=⟨M1.rows,M1.free,M1.zero,M1.allHits,M1.shape,M1.allPrices⟩
  by_cases h:one=true
  · rw [h] at eq
    obtain ⟨M,qM⟩:=fit_nine_model M1.data E (fixedTriple true) qTriple q model_one.2 eq model_one.1 hk ev br hr m
    exact no_fixed_nine_zero M V1 M1.bit0 (Or.inl M1.count4) qM hk hd ev hf hi br hr empty m top
  · have h':one=false:=Bool.eq_false_of_not_eq_true h
    rw [h'] at eq
    obtain ⟨M,qM⟩:=fit_nine_model M0.data E (fixedTriple false) qTriple q model_zero.2 eq model_zero.1 hk ev br hr m
    exact no_fixed_nine_zero M V0 M0.bit0 (Or.inl M0.count4) qM hk hd ev hf hi br hr empty m top

end Binary57.NineZero
