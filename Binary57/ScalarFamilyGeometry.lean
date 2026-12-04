import Binary57.PlaneAuxiliary
import Binary57.ScalarFamily
import Binary57.MassModel
import Binary57.FiveEvenGramModel
import Binary57.BinaryScalarIndex
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1350000

def ScalarFamily.form {r d:ℕ} (A:ScalarFamily r d) (x:Word 6):F :=
  A.bit ⟨idx x,index_lt x⟩

def ScalarFamily.polar {r d:ℕ} (A:ScalarFamily r d) (x y:Word 6):F :=
  A.form (x+y)+A.form x+A.form y

def ScalarFamily.geometricHeight {r d:ℕ} (A:ScalarFamily r d)
    (Z:Finset (Word 6)) (x:Word 6):ℤ :=
  (∑ z∈Z,((A.polar z x).val:ℤ))-(A.h:ℤ)+2*((A.form x).val:ℤ)

variable {C:BinaryCode 57} {D:Chart C 6 2} {r d:ℕ} (A:ScalarFamily r d)

private theorem mark_eval (D:Chart C 6 2) (hr:Module.finrank F (radical C)=2) (x:Word 6) :
    (∑ y:Word 6,D.planeMarkMass y*((D.quotientPair y x).val:ℤ))=D.aConst x := by
  unfold planeMarkMass aConst
  simp only [Finset.sum_mul,Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi=>?_)
  simp only [atom,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h:i∈selected C:=marked_group D hr ▸ hi
  rw [D.phase_frequency i (Finset.mem_filter.mp h).2]

 

theorem family_mass (E:Word 6≃ₗ[F] Word 6) (Z:Finset (Word 6))
    (form:∀ x,D.qBase (E x)=A.form x)
    (marks:∀ x,D.planeMarkMass (E x)=if x∈Z then 1 else 0)
    (law:∀ x≠0,A.mass x=A.geometricHeight Z x)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=2*A.h+1) :
    ∃ M:MassModel D A.mass,M.coord=E := by
  refine ⟨⟨E,fun x nx=>?_⟩,rfl⟩
  have polar (x y:Word 6):D.quotientPair (E x) (E y)=A.polar x y:=by
    have h:=D.base_add_symm ev (E x) (E y)
    rw [←map_add,form,form,form] at h
    exact (by decide : ∀ a b c d:F,a=b+c+d→d=a+b+c) _ _ _ _ h
  have e:=mark_eval D hr (E x)
  rw [←Equiv.sum_comp E.toEquiv (fun y=>D.planeMarkMass y*((D.quotientPair y (E x)).val:ℤ))] at e
  change (∑ y:Word 6,D.planeMarkMass (E y)*((D.quotientPair (E y) (E x)).val:ℤ))=_ at e
  simp only [marks,polar,ite_mul,one_mul,zero_mul,←Finset.sum_filter] at e
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter] at e
  have ht:=D.heights_plane hk ev (by omega) (E x)
  change 2*D.layerMass (E x)=_ at ht
  rw [m,form] at ht
  rw [law x nx,ScalarFamily.geometricHeight]
  push_cast at ht
  omega

end Binary57.LocalPrices
