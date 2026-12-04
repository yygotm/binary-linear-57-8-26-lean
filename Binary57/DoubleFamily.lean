import Binary57.DoubleRoot
import Binary57.DoubleSection
import Binary57.DoublePartition
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 400000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

structure Family (v : Fin 5 → V) (d : V) where
  R : Layer d
  N : edges D → Layer d
  root : R.T=A.corrected v
  nod : ∀ z,(N z).T=A.liftedHeight v z.val
  strong : ∀ ξ:V,ξ≠0 → dot d ξ=0 → walsh R.T ξ≠10
  L : V → V
  c : V → F
  Rl : R.l=L 0
  Rc : R.c=c 0
  Nl : ∀ z,(N z).l=L z.val
  Nc : ∀ z,(N z).c=c z.val
  frame : ∀ i,L (A.pt i).val=0 ∧ c (A.pt i).val=0
  odd : (∑ z,c z)=1
  quadratic : ∀ a : V,degreeLE 2 (fun z => dot a (L z))
  top : ∀ z u,(N z).T u≤5

theorem family (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val)
    (ell : delta C=96) (m : (D.group 0).card=0) (top : ∀ x:C,wt x.val≤48)
    (v : Fin 5 → V) (d : V)
    (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u)
    (aff : ∀ z,degreeLE 1 (fun u => heightParity (A.liftAt v z u).val-spike d u)) :
    Nonempty (A.Family v d) := by
  obtain ⟨L,c,form,frame,odd,quad⟩ := A.parameters ev v d rep aff
  have root := A.root_spectrum hk hd ev ell v d rep
  let R : Layer d := {
    l:=L 0,c:=c 0,T:=A.corrected v,nn:=A.corrected_nn hk hd ev ell v,total:=A.corrected_mass hk ev ell m v
    parity:=fun x => (A.corrected_parity v x).trans (form 0 x)
    inner:=fun ξ nz j => ((root ξ nz).1 j).imp_right Or.inl
    outer:=fun ξ j => (root ξ (fun e => j (by simp [e,dot]))).2 j }
  have spec (z : edges D) (ξ : V) (nz : ξ≠0) :
      (dot d ξ=0 → walsh (A.liftedHeight v z.val) ξ=2 ∨ walsh (A.liftedHeight v z.val) ξ= -6 ∨ walsh (A.liftedHeight v z.val) ξ=10) ∧
      (dot d ξ≠0 → walsh (A.liftedHeight v z.val) ξ=0 ∨ walsh (A.liftedHeight v z.val) ξ=8 ∨ walsh (A.liftedHeight v z.val) ξ= -8) := by
    have ne := (Finset.mem_filter.mp z.property).2
    rcases A.shape z.val with ⟨h,_⟩|⟨i,h,_⟩|⟨i,j,ij,h,_⟩
    · exact (ne (h ▸ D.q_zero)).elim
    · exact (ne (h ▸ (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt i).property).2).2)).elim
    · rw [h]; exact A.edge_spectrum hk hd ev ell m v d rep i j ij ξ nz
  have bounds (z : edges D) (u : V) : 0≤A.liftedHeight v z.val u ∧ A.liftedHeight v z.val u≤5 := by
    apply D.height_bounds_frame hk hd ev ell top
    intro h; have zero : z.val=0 := congrArg Prod.fst h
    exact (Finset.mem_filter.mp z.property).2 (zero ▸ D.q_zero)
  let N (z : edges D) : Layer d := {
    l:=L z.val,c:=c z.val,T:=A.liftedHeight v z.val,nn:=fun u => (bounds z u).1
    total:=by
      change (∑ u,D.fibreH z.val (u+A.origin v z.val))=10
      calc
        _=∑ u,D.fibreH z.val u := Equiv.sum_comp (Equiv.addRight (A.origin v z.val)) (D.fibreH z.val)
        _=_ := by rw [D.full_height_sums hk ev ell m,if_neg (Finset.mem_filter.mp z.property).2]
    parity:=fun x => (congrArg (fun h : ℤ => (h:F)) (A.lift_value v z.val x)).trans (form z.val x)
    inner:=fun ξ nz => (spec z ξ nz).1
    outer:=fun ξ j => (spec z ξ (fun e => j (by simp [e,dot]))).2 j }
  exact ⟨⟨R,N,rfl,fun _ => rfl,fun ξ nz j => by have h := (root ξ nz).1 j; change walsh (A.corrected v) ξ≠10; omega,
    L,c,rfl,rfl,fun _ => rfl,fun _ => rfl,frame,odd,quad,fun z u => (bounds z u).2⟩⟩

end Binary57.FiveFrame
