import Binary57.DoubleParity
import Binary57.FrameAffine
import Binary57.SupportRanks
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open Binary60.Low (sumDeg monoDegree monoDegBound constDeg addDeg bitCases)
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 550000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

theorem last_monomial {f : V → F} (h : degreeLE 4 f) (zero : ∑ x,f x=0) : degreeLE 3 f := by
  obtain ⟨S,bound,rep⟩ := anf_of_degree h
  have rem (s : Finset (Fin 4)) (ne : s≠Finset.univ) : s.card≤3 := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ne); simp at this; omega
  have van (s : Finset (Fin 4)) (ne : s≠Finset.univ) : ∑ x,mono s x=0 :=
    degree_sum_zero (monoDegree s) (by have := rem s ne; omega)
  have non : (Finset.univ : Finset (Fin 4))∉S := by
    intro mem
    simp_rw [rep] at zero; rw [Finset.sum_comm] at zero
    have eq := Finset.sum_eq_single_of_mem Finset.univ mem (fun b _ nb => van b nb)
    change (∑ s∈S,∑ x,mono s x)=_ at eq
    rw [eq] at zero
    have one : (∑ x : V,mono Finset.univ x)=1 := by decide +kernel
    exact one_ne_zero (one.symm.trans zero)
  rw [funext rep]
  exact sumDeg 3 S _ (fun t ht => monoDegBound (monoDegree _) (rem t (fun e => non (e ▸ ht))))

theorem section_pair (v : Fin 5 → V) (a b : V) :
    dot (A.affineLinear v a).val (A.affineLinear v b).val=D.quotientPair b a := by
  have split (x : V) : A.affineLinear v x=D.sectionL x+D.rootL (A.shiftMap v x) := by
    change D.coords (x,_) = D.coords (x,0)+D.coords (0,_)
    rw [←map_add]; simp
  rw [split,split,Submodule.coe_add,Submodule.coe_add,dot_add_left,dot_add_right,dot_add_right]
  have ra := D.root (A.shiftMap v a); have rb := D.root (A.shiftMap v b)
  change ∀ y : C,dot y.val (D.rootL (A.shiftMap v a)).val=0 at ra
  change ∀ y : C,dot y.val (D.rootL (A.shiftMap v b)).val=0 at rb
  rw [rb,rb,dot_comm (D.rootL _).val,ra]; simp; rfl

theorem origin_sum (ev : ∀ x : C,2∣wt x.val) (v : Fin 5 → V) :
    (∑ z,heightParity (A.liftAt v z 0).val)=1 := by
  let f (x : C) := heightParity x.val
  let g (z : V) := f (A.liftAt v z 0)
  have gd : degreeLE 4 g := A.restrict_degree (height_degree ev) v 0
  by_contra no
  have zero : ∑ z,g z=0 := (bitCases _).resolve_right no
  have d3 := last_monomial gd zero
  let p (i : Fin 5) := (A.pt i).val
  let K := A.affineLinear v
  let x := D.rootL ((∑ j,v j)+0)
  have tr := fourth_polarization ev (K (p 0)) (K (p 1)) (K (p 2)) (K (p 3)) x
  have compose : diff (p 3) (diff (p 2) (diff (p 1) (diff (p 0) g))) 0=
      diff (K (p 3)) (diff (K (p 2)) (diff (K (p 1)) (diff (K (p 0)) f))) x := by
    simp only [g,A.linear_translate,diff,map_add,map_zero,zero_add,K,x,f]; abel_nf
  have eq := d3 (p 0) (p 1) (p 2) (p 3) 0
  rw [compose] at eq
  change diff _ (diff _ (diff _ (diff _ (fun y : C => heightParity y.val)))) _=0 at eq
  rw [tr] at eq
  simp only [K,A.section_pair,p,A.B] at eq
  exact (by decide : ¬(face 0 1*face 2 3+face 0 2*face 1 3+face 0 3*face 1 2=0)) eq

theorem parameters (ev : ∀ x : C,2∣wt x.val) (v : Fin 5 → V) (d : V)
    (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u)
    (aff : ∀ z,degreeLE 1 (fun u => heightParity (A.liftAt v z u).val-spike d u)) :
    ∃ L : V → V,∃ c : V → F,
      (∀ z u,heightParity (A.liftAt v z u).val=bitValue d (L z) (c z) u) ∧
      (∀ i,L (A.pt i).val=0 ∧ c (A.pt i).val=0) ∧ (∑ z,c z)=1 ∧
      ∀ a : V,degreeLE 2 (fun z => dot a (L z)) := by
  choose L eq using fun z => Binary60.affine_character (aff z)
  let c (z : V) := heightParity (A.liftAt v z 0).val-spike d 0
  have form (z u) : heightParity (A.liftAt v z u).val=bitValue d (L z) (c z) u := by
    have e := eq z u; dsimp only [bitValue,c]; linear_combination e
  have pt (i : Fin 5) (u : V) : heightParity (A.liftAt v (A.pt i).val u).val=spike d u := by
    rw [A.lift_point]; change ((D.fibreH _ (v i+u):ℤ):F)=_; rw [rep]
    simp only [spike,atom,add_left_cancel_iff,add_eq_left]
  refine ⟨L,c,form,fun i => ?_,?_,fun a => ?_⟩
  · have cz : c (A.pt i).val=0 := by simp [c,pt]
    refine ⟨?_,cz⟩
    funext j
    have e := form (A.pt i).val (Pi.single j 1)
    rw [pt,bitValue,cz,add_zero] at e
    have z : dot (Pi.single j 1) (L (A.pt i).val)=0 := by linear_combination -e
    simpa [dot,Pi.single_apply,ite_mul] using z
  · simp only [c,Finset.sum_sub_distrib,A.origin_sum ev,Finset.sum_const,Finset.card_univ,
      show Fintype.card V=16 by decide,nsmul_eq_mul,show ((16:Nat):F)=0 by decide,zero_mul,sub_zero]
  · let f := fun x : C => heightParity x.val
    have deg := A.restrict_degree (radical_difference_deg ev (D.root a)) v 0
    let s := spike d 0-spike d a
    have e (z : V) : dot a (L z)=diff (D.rootL a) f (A.liftAt v z 0)+s := by
      have aa := form z a; have zz := form z 0
      simp only [bitValue,show dot (0:V) (L z)=0 by simp [dot],add_zero] at aa zz
      dsimp only [diff,f,s]
      rw [←A.lift_root_add,zero_add]; linear_combination zz-aa
    rw [funext e]; exact addDeg 2 deg (constDeg 2 s)

end Binary57.FiveFrame
