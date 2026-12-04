import Binary57.RootPlaneMean
import Binary57.SingularHeight
import Binary57.SupportConclusions
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

private theorem erase_lower {X:Type*} [Fintype X] [DecidableEq X] (S:Finset X) (o:X) (h:X → ℤ)
    (pos:∀ x,x≠o → (if x∈S then (1:ℤ) else 0)≤h x) :
    (S.card:ℤ)≤(∑ x∈Finset.univ.erase o,h x)+1 := by
  let g (x:X) : ℤ := if x∈S then 1 else 0
  have total : (∑ x:X,g x)=(S.card:ℤ) := by simp [g]
  have atzero : g o≤1 := by dsimp [g]; split <;> decide
  have cut := Finset.sum_erase_add (Finset.univ : Finset X) g (Finset.mem_univ o)
  rw [total] at cut
  have e := Finset.sum_le_sum (s:=Finset.univ.erase o) (fun x hx => pos x (Finset.mem_erase.mp hx).1)
  change (∑ x∈Finset.univ.erase o,g x)≤_ at e; omega

theorem singular_lower {C : BinaryCode 57} (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) : ((supportLayer C 0).card:ℤ)≤singularTotal C+1 := by
  apply erase_lower (supportLayer C 0) (0:C) (fun x => if halfBit x.val=0 then height x.val else 0)
  intro x nx
  have nn := Chart.height_nonneg_word hd ev x nx
  simp only [supportLayer,Finset.mem_filter,Finset.mem_univ,true_and]
  split_ifs with a b b
  · have pos : height x.val≠0 := by intro z; have f := a.1; simp [heightParity,z] at f
    omega
  · exact (b a.2).elim
  · exact nn
  · omega

theorem singular_136 {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=136)
    (dim : Module.finrank F (radical C)=0) : singularTotal C=2*((nonsing C).card:ℤ)-33 := by
  have h := singular_sum hk ev hf hi (by omega)
  rw [all_marked dim,Finset.card_univ,Fintype.card_fin,show gamma C=16 by rw [gamma,ell]; decide,ell] at h
  norm_num1 at h; omega

theorem singular_120 {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=120)
    (dim : Module.finrank F (radical C)=0) : singularTotal C=79-2*((nonsing C).card:ℤ) := by
  have h := singular_sum hk ev hf hi (by omega)
  rw [all_marked dim,Finset.card_univ,Fintype.card_fin,show gamma C= -16 by rw [gamma,ell]; decide,ell] at h
  norm_num1 at h; omega

theorem singular_plane {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (D : Chart C 6 2)
    (dim : Module.finrank F (radical C)=2) :
    (delta C=112 → singularTotal C=21+2*(D.nConst:ℤ)-4*(nonsing C).card) ∧
    (delta C=144 → singularTotal C=25-2*(D.nConst:ℤ)+4*(nonsing C).card) := by
  constructor <;> intro branch
  all_goals have h := singular_sum hk ev hf hi (by omega)
  all_goals rw [marked_group D dim,←Chart.nConst,gamma,branch] at h
  all_goals norm_num1 at h; omega

theorem min_marks_136 {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (branch : delta C=136) (dim : Module.finrank F (radical C)=0) : 21≤(nonsing C).card := by
  have a := singular_lower hd ev
  have b := (eight_layers hk ev dim false).1
  change 10≤(supportLayer C 0).card at b
  have e := singular_136 hk ev hf hi branch dim
  omega

 

theorem singular_spans {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val)
    (hr : Module.finrank F (radical C)=0) (l : C →ₗ[F] F) (ne : l≠0) :
    ∃ x∈supportLayer C 0,l x≠0 := by
  obtain ⟨e,eq⟩ := coordinates_of_rank (k:=4) (r:=0) hk ev hr
  have forms := (support_model C 4 0 e (model 4 0) ev (even_model 4 0)
    (fun x y => (eq x y).trans (model_dot 4 0 x y).symm) model_weight8 (by decide) rfl).2
  let f := layerBit e 0
  have gram : ∀ i j,layerGram f i j=Cost.fieldBit (targetGram 4 i j) := forms false
  by_contra! no
  apply ne; apply LinearMap.ext; intro x
  obtain ⟨v,rfl⟩ := e.surjective x
  have h := synthesis f gram v
  rw [←h]; change l (e (∑ t : Binary60.Low.supp f,layerPair v t.val • t.val))=0
  rw [map_sum,map_sum]; apply Finset.sum_eq_zero; intro t _
  rw [map_smul,map_smul]
  have mem := (layer_indicator e 0 t.val).mp (Binary60.Low.mem_supp.mp t.property)
  rw [no (e t.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩),smul_zero]

end Binary57.Marks
