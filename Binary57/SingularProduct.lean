import Binary57.JointHalfLoss
import Binary57.MarkedCounts
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem total_product_at (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (z:Word 6) (nz:z≠0) (u:Word 2) (j:Fin 57)
    (active:(D.word z u).val j≠0) :
    products (D.word z u) j=22+4*((D.qBase z).val:ℤ)+2*D.layerMass z-9*D.ht z u := by
  have nonrad:D.word z u∉radical C:=by
    rw [←D.root_range hr]
    rintro ⟨v,e⟩
    have ep:(0,v)=(z,u):=D.coords.injective e
    exact nz (congrArg Prod.fst ep).symm
  have a:ones (selected C) (D.word z u)=D.aConst z:=by
    rw [marked_group D hr]
    apply Finset.sum_congr rfl
    intro i mi
    rw [D.eval, (Finset.mem_filter.mp mi).2, AddMonoidHom.zero_apply,add_zero]
  have l:=lambda_counts (D.word z u)
  simp only [empty,Finset.card_empty,ones,Finset.sum_empty,Nat.cast_zero,mul_zero,sub_zero,add_zero] at l
  change lambda (D.word z u)=((selected C).card:ℤ)-2*ones (selected C) (D.word z u) at l
  rw [a,marked_group D hr] at l
  change lambda (D.word z u)=(D.nConst:ℤ)-2*D.aConst z at l
  have h:=product_identity hk hf hi ev (by omega) (D.word z u) nonrad j active
  have h' := t_split (ev (D.word z u))
  change tval (D.word z u).val=2*D.ht z u+bitOdd (D.word z u).val at h'
  have o := four_height (ev (D.word z u))
  rw [D.q_descends hk ev (by omega) z u] at o
  change 4*D.ht z u=(wt (D.word z u).val:ℤ)-28+2*((D.qBase z).val:ℤ) at o
  have b:=weight_t (ev (D.word z u))
  change (wt (D.word z u).val:ℤ)=26+2*tval (D.word z u).val at b
  rw [l,h',show gamma C= -32 by rw [gamma,br]; decide] at h
  have v:=D.heights_plane hk ev (by omega) z
  change 2*D.layerMass z=_ at v
  omega

theorem cap_mass_four (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (z:Word 6) (nz:z≠0) (v:D.layerMass z=4) (u:Word 2) : D.ht z u≤3 := by
  have nx:D.word z u≠0:=fun e=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))
  obtain ⟨j,hj⟩:=active_bit nx
  have a:=D.total_product_at hk ev hf hi br hr empty z nz u j hj
  have p:=product_nonneg hd ev (D.word z u) j hj
  have q:((D.qBase z).val:ℤ)≤1:=by have c:=(D.qBase z).val_lt; omega
  omega
end Binary57.Chart
