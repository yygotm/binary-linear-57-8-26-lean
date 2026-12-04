import Binary57.NineZeroModelClose
import Binary57.NineZeroWittBasis
import Binary57.PlaneAuxiliary
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open Binary57.LocalPrices.EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

def geometricNine (q:Word 6→F) (Z:Finset (Word 6)) (x:Word 6):ℤ :=
  (∑ z∈Z,((q (z+x)+q z+q x).val:ℤ))-4+2*(q x).val

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9}

theorem marked_image (H:NineChart D m) :
    (D.group 0).image D.frequency=Finset.univ.image H.mark :=by
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨t,e⟩:=(D.siteIndex m).surjective ⟨i,hi⟩
    refine ⟨H.perm t,?_⟩
    unfold NineChart.mark NineChart.point
    rw [H.E.symm_apply_apply,H.perm.symm_apply_apply,markedAt,e]
  · rintro ⟨i,rfl⟩
    refine ⟨(D.siteIndex m (H.perm.symm i)).val,(D.siteIndex m (H.perm.symm i)).property,?_⟩
    unfold NineChart.mark NineChart.point
    rw [H.E.symm_apply_apply,markedAt]

theorem fit_nine_model (T:Data) (E:Word 6≃ₗ[F] Word 6)
    (Z:Finset (Word 6)) (Q:Word 6→F)
    (q:∀ x,D.qBase (E x)=Q x) (mass:∀ x≠0,T.height x=geometricNine Q Z x)
    (marks:∀ x,D.planeMarkMass (E x)=if x∈Z then 1 else 0)
    (qb:∀ x,(Q x).val=T.quad x)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9):
    ∃ M:MassModel D T.height,∀ x,(D.qBase (M.coord x)).val=T.quad x :=by
  refine ⟨⟨E,fun x nx=>?_⟩,fun x=>?_⟩
  · have bill:D.multEval D.planeMarkMass (E x)=D.aConst (E x):=by
      unfold multEval planeMarkMass aConst
      simp only [Finset.sum_mul,Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i hi=>?_)
      simp only [atom,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      have h:i∈selected C:=marked_group D hr ▸ hi
      rw [D.phase_frequency i (Finset.mem_filter.mp h).2]
    have eq (p x:Word 6):D.quotientPair (E p) (E x)=Q (p+x)+Q p+Q x:=by
      have k:=D.base_add_symm ev (E p) (E x)
      rw [←map_add,q,q,q] at k
      exact (by decide : ∀ a b c d:F,a=b+c+d→d=a+b+c) _ _ _ _ k
    rw [multEval,←Equiv.sum_comp E.toEquiv (fun p=>
      D.planeMarkMass p*((D.quotientPair p (E x)).val:ℤ))] at bill
    change (∑ p:Word 6,D.planeMarkMass (E p)*((D.quotientPair (E p) (E x)).val:ℤ))=_ at bill
    simp only [eq,marks,ite_mul,one_mul,zero_mul,←Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter] at bill
    have v:=D.heights_plane hk ev (by omega) (E x)
    change 2*D.layerMass (E x)=_ at v
    rw [m,q] at v
    rw [mass x nx,geometricNine]
    push_cast at v
    omega
  · change (D.qBase (E x)).val=T.quad x
    rw [q,qb]

end Binary57.NineZero
