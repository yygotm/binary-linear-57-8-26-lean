import Binary57.PeakFrequency
import Binary57.PeakTriangle
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic PeakGraph
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

theorem single_peak_impossible (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96) (m : (D.group 0).card=0)
    (v : Fin 5 → Word 4) (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i) u) : False := by
  let ρ := ∑ i,v i
  obtain ⟨ne,three⟩ := A.seven_triples hk hd ev ell m v rep
  let X := orth7 ρ
  have card : Fintype.card X=7 := (Fintype.card_coe _).trans (seven_card ρ ne)
  let G := fun ξ : X => D.group (dotHom ξ.val)
  let y := fun i : Fin 5 => D.word (A.pt i).val (v i)
  have incidence (ξ : X) : ∃ t : Edge,∀ e a b,a≠b → ends e={a,b} →
      (∑ p : G ξ,sign ((y a).val p.val+(y b).val p.val))=if inside e t then 3 else -1 := by
    obtain ⟨nz,orth⟩ := (Finset.mem_filter.mp ξ.property).2
    apply one_triangle (I:=↥(G ξ)) (bit:=fun j (p : G ξ) => (y j).val p.val)
    · exact (Fintype.card_coe _).trans (three _ nz orth)
    · intro j; rw [Finset.sum_coe_sort (G ξ) (fun p : Fin 57 => sign ((y j).val p))]
      have eq := D.atom_sign hk ev ell (rep j) ξ.val nz
      have z : v j+v j=0 := (add_eq_zero_iff_eq _ _).mpr rfl
      rw [z] at eq; simp only [dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,show sign 0=1 by decide] at eq
      change D.liftSign (dotHom ξ.val) (A.pt j).val (v j)= -1
      omega
    · intro p
      have eq := A.five_parity v _ p.val p.property
      exact eq.trans orth
  choose tri ht using incidence
  apply graph_impossible card tri
  intro e
  obtain ⟨a,b,ab,edge⟩ := endpoints e
  let z := (A.pt a).val+(A.pt b).val
  let o := v a+v b
  let T := fun u => D.fibreH z (u+o)
  have q : D.q z=1 := by
    have qa := (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt a).property).2).2
    have qb := (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt b).property).2).2
    rw [show z=_ from rfl,D.q_add ev,qa,qb,A.B]; simp [face,ab]
  have zn : z≠0 := by intro h; rw [h,D.q_zero] at q; exact zero_ne_one q
  have total : ∑ u,T u=10 := by
    have eq := Equiv.sum_comp (Equiv.addRight o) (D.fibreH z)
    change (∑ u,T u)=_ at eq; rw [eq,D.full_height_sums hk ev ell m z,q]; decide
  have nonneg (u) : 0≤T u := by
    have nn : D.word z (u+o)≠0 := fun h => zn (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h))
    have w := hd _ (D.word z (u+o)).property (fun h => nn (Subtype.ext h))
    have eq := D.fibre_height hk ev ell z (u+o)
    change 26≤wt (D.word z (u+o)).val at w
    change 0≤D.fibreH z (u+o); rw [q,show (1:F).val=1 by decide] at eq; omega
  have affine : degreeLE 1 (fun u => ((T u):F)) := by
    let w : Fin 5 → Word 4 := fun _ => 0
    have fix (z u : Word 4) : A.liftAt w z u=D.word z u := by simp [liftAt,shiftMap,w]
    have af := A.affine_slices ev w (fun _ => 0) (fun j u => by
      rw [fix]; change ((D.fibreH _ u:ℤ):F)=0
      rw [rep,Int.cast_add,CharTwo.add_self_eq_zero]) z
    simp only [fix,sub_zero] at af
    have ar : degreeLE 1 (fun u => ((D.fibreH z u):F)) := af
    exact Binary60.Low.translateDeg 1 o (f:=fun u => ((D.fibreH z u):F)) ar
  refine incidence_counts ρ ne T nonneg total affine (fun ξ => inside e (tri ξ)) ?_
  intro ξ
  have nz := (Finset.mem_filter.mp ξ.property).2.1
  have eq := ht ξ e a b ab edge
  rw [Finset.sum_coe_sort (G ξ) (fun p : Fin 57 => sign ((y a).val p+(y b).val p))] at eq
  have pair : y a+y b=D.word z o := by change D.coords _+D.coords _=D.coords _; rw [←map_add]; rfl
  have sums : D.liftSign (dotHom ξ.val) z o=if inside e (tri ξ) then 3 else -1 := by
    convert eq using 1
    apply Finset.sum_congr rfl; intro p _
    exact congrArg sign (congrArg (fun u : C => u.val p) pair.symm)
  have wal := walsh_move (D.fibreH z) o ξ.val
  change walsh T ξ.val=_ at wal
  rw [D.walsh_height hk ev ell z _ nz] at wal
  have signEq := D.liftSign_eq (dotHom ξ.val) z o
  change _=D.signedGroup (dotHom ξ.val) z*sign (dot o ξ.val) at signEq
  rw [dot_comm ξ.val o] at wal; rw [sums] at signEq
  cases bit : inside e (tri ξ) <;> simp only [bit,ite_true,ite_false,Bool.false_eq_true] at signEq ⊢ <;>
    linear_combination wal+2*signEq

end Binary57.FiveFrame
