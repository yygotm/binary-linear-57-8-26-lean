import Binary57.EllipticNoZero
import Binary57.MarkParity
import Binary57.GraphNeighbors
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 730000
variable {C:BinaryCode 57}

theorem elliptic_positive_range (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) :
    6≤(nonsing C).card ∧ (nonsing C).card≤22 ∧ 2∣(nonsing C).card := by
  have ne:=elliptic_has_mark hk hd ev hf hi ell hr top
  have opts:=(elliptic_mark_cases hk hd ev hf hi ell hr top).resolve_left (fun z=>ne (Finset.card_eq_zero.mp z))
  have up:=graph_small hk ev hr (goods C) (fun _ m=>in_goods m) (max_degree hk hd ev hi hr (goods C) (fun _ m=>in_goods m))
  have lo:=good_almost hk hd ev hf hi top
  exact ⟨opts.1,by omega,opts.2⟩

theorem six_mass (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (six:(nonsing C).card=6) {c:C} (gc:c∈goods C) : L c=3 ∧ perpMass L c=14 := by
  have cw:=good_L hi c gc; have deg:=good_degree_formula hk hd ev hf hi ell hr c gc
  have mass:=perp_formula hk ev hf hi ell hr c (in_goods gc).1
  rw [six] at deg mass; constructor <;> omega

theorem six_cross (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (six:(nonsing C).card=6) {c d:C} (gc:c∈goods C) (gd:d∈goods C) (one:dot c.val d.val=1):
    crossMass L c d=1 ∧ L (c+d)=0 := by
  have h:=cross_formula hk ev hf hi ell hr c d (in_goods gc).1 (in_goods gd).1 one
  rw [six,(six_mass hk hd ev hf hi ell hr six gc).1,(six_mass hk hd ev hf hi ell hr six gd).1] at h
  have p:=cross_nonneg hd ev c d; have q:=L_nonneg hd ev (c+d); omega

theorem crossing_point {c d z:C} (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (a:dot z.val c.val=0) (b:dot z.val d.val=0):L z≤crossMass L c d:=by
  have non (x:C):0≤(if dot x.val c.val=0 ∧ dot x.val d.val=0 then L x else 0):=by split <;> first | exact L_nonneg hd ev x | rfl
  have h:=Finset.single_le_sum (s:=Finset.univ) (fun x _=>non x) (Finset.mem_univ z)
  simpa only [crossMass,if_pos (And.intro a b)] using h

theorem six_degree_one (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (six:(nonsing C).card=6) {c:C} (gc:c∈goods C) : (neighbors (goods C) c).card≤1 := by
  apply Finset.card_le_one.mpr; intro x mx y my; by_contra ne
  obtain ⟨gx,nx,ox⟩:=Finset.mem_filter.mp mx; obtain ⟨gy,ny,oy⟩:=Finset.mem_filter.mp my
  rcases Binary60.Low.bitCases (dot x.val y.val) with p|p
  · exact triangle_contra hk hd ev hi hr c x y (in_goods gc) (in_goods gx) (in_goods gy)
      nx.symm ny.symm ne ox oy p
  · have a:=crossing_point hd ev ox oy; have s:=six_cross hk hd ev hf hi ell hr six gx gy p
    have t:=six_mass hk hd ev hf hi ell hr six gc; omega
end Binary57.Marks
