import Binary57.EightMarkOnly
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57}
 
theorem eight_good_mass (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) (c:C) (gc:c∈goods C):L c=3:=by
  have eight:=elliptic_eight_marks hk hd ev hf hi ell hr top
  rcases good_L hi c gc with three|five
  · exact three
  · have deg:=good_degree_formula hk hd ev hf hi ell hr c gc
    rw [eight,five] at deg
    have near:=good_almost hk hd ev hf hi top; have er:=Finset.card_erase_add_one gc
    obtain ⟨d,md⟩:=Finset.card_pos.mp (show 0<((goods C).erase c).card by omega)
    obtain ⟨dc,gd⟩:=Finset.mem_erase.mp md
    have pair:dot c.val d.val=1:=by
      apply (Binary60.Low.bitCases _).resolve_left; intro z
      have m:d∈neighbors (markedWords C) c:=Finset.mem_filter.mpr ⟨all_good_mem gd,dc,z⟩
      have pos:=Finset.card_pos.mpr ⟨d,m⟩; omega
    have formula:=cross_formula hk ev hf hi ell hr c d (in_goods gc).1 (in_goods gd).1 pair
    have pos:=cross_nonneg hd ev c d; have sum:=L_nonneg hd ev (c+d); have other:=good_L hi d gd
    rw [eight,five] at formula; omega

theorem eight_shared_point (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) {c d z:C} (gc:c∈goods C) (gd:d∈goods C) (gz:z∈goods C)
    (one:dot c.val d.val=1) (zc:dot z.val c.val=0) (zd:dot z.val d.val=0):
    crossMass L c d=3 ∧ L (c+d)=0:=by
  have f:=cross_formula hk ev hf hi ell hr c d (in_goods gc).1 (in_goods gd).1 one
  have lo:=crossing_point hd ev zc zd
  have mass:=eight_good_mass hk hd ev hf hi ell hr top
  rw [mass c gc,mass d gd,elliptic_eight_marks hk hd ev hf hi ell hr top] at f
  rw [mass z gz] at lo
  have non:=L_nonneg hd ev (c+d); omega
end Binary57.Marks
