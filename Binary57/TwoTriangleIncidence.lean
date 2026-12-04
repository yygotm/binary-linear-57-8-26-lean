import Binary57.ThirteenPositiveFirst
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem in_triangle {x a b:Word 6}:x∈triangle a b ↔ x=a ∨ x=b ∨ x=a+b := by
  simp [triangle]

theorem three_to_one (A B:Finset (Word 6)) (x y z:Word 6)
    (hx:x∈A∪B) (hy:y∈A∪B) (hz:z∈A∪B) :
    (x∈A ∧ y∈A) ∨ (x∈A ∧ z∈A) ∨ (y∈A ∧ z∈A) ∨
    (x∈B ∧ y∈B) ∨ (x∈B ∧ z∈B) ∨ (y∈B ∧ z∈B) := by
  simp only [Finset.mem_union] at hx hy hz
  tauto

theorem triangle_permute {a b:Word 6} (size:(triangle a b).card=3):
    triangle a (a+b)=triangle a b ∧ triangle b (a+b)=triangle a b := by
  change _ ∧ _
  have z (v:Word 6):v+v=0:=funext (fun j=>CharTwo.add_self_eq_zero (v j))
  have e (x y:Word 6):x+(x+y)=y:=by rw [←add_assoc,z,zero_add]
  constructor
  · ext z; simp only [in_triangle,e]; tauto
  · ext z; simp only [in_triangle,add_comm a b,e]; tauto

theorem positive_fixed_triangle {O:Finset (Word 6)} {a b c d x y:Word 6}
    (mA:(triangle a b).card=3) (mB:(triangle c d).card=3) (xy:x≠y)
    (nx:x≠0) (ny:y≠0) (o:O=triangle a b∪triangle c d)
    (inc:triangle x y⊆O) :
    triangle a b=triangle x y ∨ triangle c d=triangle x y := by
  have incl:triangle x y⊆triangle a b∪triangle c d:=by rw [←o]; exact inc
  have xa:x∈triangle a b∪triangle c d:=incl (in_triangle.mpr (Or.inl rfl))
  have ya:y∈triangle a b∪triangle c d:=incl (in_triangle.mpr (Or.inr (Or.inl rfl)))
  have za:x+y∈triangle a b∪triangle c d:=incl (in_triangle.mpr (Or.inr (Or.inr rfl)))
  have xz:x≠x+y:=fun h=>ny (add_left_cancel (h.symm.trans (add_zero x).symm))
  have yz:y≠x+y:=fun h=>nx (add_right_cancel (h.symm.trans (zero_add y).symm))
  rcases three_to_one _ _ x y (x+y) xa ya za with e|e|e|e|e|e
  · exact Or.inl (two_of_triangle mA x y e.1 e.2 xy)
  · exact Or.inl ((two_of_triangle mA x (x+y) e.1 e.2 xz).trans (triangle_permute (triangle_card x y nx ny xy)).1)
  · exact Or.inl ((two_of_triangle mA y (x+y) e.1 e.2 yz).trans (triangle_permute (triangle_card x y nx ny xy)).2)
  · exact Or.inr (two_of_triangle mB x y e.1 e.2 xy)
  · exact Or.inr ((two_of_triangle mB x (x+y) e.1 e.2 xz).trans (triangle_permute (triangle_card x y nx ny xy)).1)
  · exact Or.inr ((two_of_triangle mB y (x+y) e.1 e.2 yz).trans (triangle_permute (triangle_card x y nx ny xy)).2)

 
theorem triangle_incidence {x y:Word 6} (sz:(triangle x y).card=3) (j:Fin 8):
    (∑ p∈triangle x y,(blockEmbed p j).val)=
      if blockEmbed x j=0 ∧ blockEmbed y j=0 then 0 else 2 := by
  have n1:x∉({y,x+y}:Finset (Word 6)):=by
    intro e
    rw [triangle,Finset.insert_eq_of_mem e] at sz
    have h:=Finset.card_insert_le y ({x+y}:Finset (Word 6))
    rw [Finset.card_singleton,sz] at h
    omega
  have n2:y∉({x+y}:Finset (Word 6)):=by
    intro h
    have y' :=Finset.mem_singleton.mp h
    unfold triangle at sz
    rw [←y',Finset.pair_eq_singleton] at sz
    have h:=Finset.card_insert_le x ({y}:Finset (Word 6))
    rw [Finset.card_singleton,sz] at h
    omega
  rw [triangle,Finset.sum_insert n1,Finset.sum_insert n2,Finset.sum_singleton,map_add,Pi.add_apply]
  exact (by decide : ∀ a b:F,a.val+(b.val+(a+b).val)=(if a=0 ∧ b=0 then 0 else 2)) _ _

end Binary57.EightOdd
