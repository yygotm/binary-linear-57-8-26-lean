import Binary57.RootTwo
import Binary57.FrameMultiplicity
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 400000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)
noncomputable def edges (D : Chart C 4 4) := Finset.univ.filter (fun z => D.q z≠0)

theorem split_fibres {X : Type*} [AddCommMonoid X] (f : V → X) :
    ∑ z,f z=f 0+(∑ i,f (A.pt i).val)+∑ z∈edges D,f z := by
  let S := Finset.univ.filter (fun z => D.q z=0)
  have mem : 0∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.q_zero⟩
  have e := Finset.sum_erase_add (f:=f) S mem
  have s := Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => D.q z=0) f
  have p : (∑ i,f (A.pt i).val)=∑ z∈D.framePoints,f z := by
    rw [←Finset.sum_coe_sort D.framePoints f]; exact Equiv.sum_comp A.pt (fun t => f t.val)
  rw [p]; change (∑ z∈D.framePoints,f z)+f 0=∑ z∈S,f z at e
  change (∑ z∈S,f z)+(∑ z∈edges D,f z)=_ at s
  rw [←s,←e]; ac_rfl

include A in
theorem ten_edges : (edges D).card=10 := by
  have h := A.split_fibres (fun _ => (1:Nat))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    show Fintype.card V=16 by decide,Fintype.card_fin] at h
  change 16=1+5+(edges D).card at h
  omega

theorem pair_all {X : Type*} [AddCommMonoid X] (v : Fin 5 → V) (g : C → X) :
    ∑ x : C,g x=∑ z,∑ u,g (A.liftAt v z u) := by
  rw [←Equiv.sum_comp D.coords.toEquiv g,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro z _
  exact (Equiv.sum_comp (Equiv.addLeft (A.shiftMap v z+∑ i,v i)) (fun u => g (D.word z u))).symm
end Binary57.FiveFrame
