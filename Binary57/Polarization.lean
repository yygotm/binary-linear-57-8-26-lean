import Binary57.Moments57
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

def halfBit {n : ℕ} (x : Word n) : F := ((hammingNorm x/2 : ℕ) : F)

def height {n : ℕ} (x : Word n) : ℤ :=
  ((hammingNorm x : ℤ)-28 + 2*(halfBit x).val)/4

def heightParity {n : ℕ} (x : Word n) : F := (height x : F)

theorem four_height {n : ℕ} {x : Word n} (h : 2 ∣ hammingNorm x) :
    4*height x=(hammingNorm x:ℤ)-28+2*(halfBit x).val := by
  simp only [height,halfBit,ZMod.val_natCast]
  omega

theorem halfBit_add {n} {C : BinaryCode n} (ev : ∀ x : C, 2 ∣ hammingNorm x.val) (x y : C) :
    halfBit (x+y).val = halfBit x.val + halfBit y.val + dot x.val y.val := by
  have w := weight_add x.val y.val
  change hammingNorm (x+y).val + 2*overlap x.val y.val = _ at w
  have a := ev x; have b := ev y; have c := ev (x+y)
  have h : hammingNorm (x+y).val/2 + overlap x.val y.val =
      hammingNorm x.val/2 + hammingNorm y.val/2 := by omega
  have z := congrArg (fun k : ℕ => (k:F)) h
  simp only [Nat.cast_add] at z
  change halfBit (x+y).val + (overlap x.val y.val:F) = halfBit x.val + halfBit y.val at z
  rw [overlap_mod] at z
  exact (by decide : ∀ h a b c : F,h+c=a+b → h=a+b+c) _ _ _ _ z

private theorem weight_four {n} {C : BinaryCode n} (a b c d x : C) :
    8 ∣ diff d (diff c (diff b (diff a (fun y : C => (hammingNorm y.val : ℤ))))) x := by
  have bit (x a b c d : F) : diff d (diff c (diff b (diff a (fun s : F => (s.val:ℤ))))) x =
      -8 * sign x * a.val * b.val * c.val * d.val := by revert x a b c d; decide
  let T := fun y : C => ∑ i, ((y.val i).val:ℤ)
  have eqW : (fun y : C => (hammingNorm y.val:ℤ))=T := by funext y; simp [T,norm_eq_sum]
  rw [eqW]
  refine ⟨-(∑ i,sign (x.val i)*(a.val i).val*(b.val i).val*(c.val i).val*(d.val i).val),?_⟩
  rw [mul_neg,← neg_mul]
  simp only [T,diff,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [diff,Submodule.coe_add,Pi.add_apply,mul_assoc] using
    (bit (x.val i) (a.val i) (b.val i) (c.val i) (d.val i))

 
private theorem affine_quadratic {n} {C : BinaryCode n} (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (a b c d x : C) :
    diff d (diff c (diff b (fun y : C => (halfBit a.val+dot y.val a.val)*halfBit y.val))) x =
      dot b.val a.val*dot d.val c.val + dot c.val a.val*dot d.val b.val +
      dot d.val a.val*dot c.val b.val := by
  simp only [diff,halfBit_add ev]
  simp only [Submodule.coe_add,dot_add_left,dot_add_right]
  ring

theorem fourth_polarization {n} {C : BinaryCode n} (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (a b c d x : C) :
    diff d (diff c (diff b (diff a (fun y : C => heightParity y.val)))) x =
    dot a.val b.val*dot c.val d.val + dot a.val c.val*dot b.val d.val +
      dot a.val d.val*dot b.val c.val := by
  let A := fun y : C => halfBit a.val+dot y.val a.val
  let I := fun y : C => ((A y).val:ℤ)
  let Q := fun y : C => ((halfBit y.val).val:ℤ)
  let V := fun y : C => I y*Q y
  let H := fun y : C => height y.val
  let W := fun y : C => (hammingNorm y.val:ℤ)
  have shift (y : C) : halfBit (y+a).val = halfBit y.val+A y := by
    rw [halfBit_add ev]; dsimp [A]; ring
  have dQ (y : C) : diff a Q y = I y - 2*V y := by
    have tab : ∀ s z : F,((s+z).val:ℤ)-s.val = z.val-2*((z.val:ℤ)*s.val) := by decide
    dsimp only [diff,Q,V,I]; rw [shift]; exact tab _ _
  have ai (y k : C) : A (y+k) = A y + dot k.val a.val := by
    dsimp only [A]; rw [Submodule.coe_add,dot_add_left]; ring
  have dI : 4 ∣ diff d (diff c (diff b I)) x := by
    have tab : ∀ p u v w : F,4 ∣ diff w (diff v (diff u (fun s : F => (s.val:ℤ)))) p := by
      decide
    simpa only [I,diff,ai] using (tab (A x) (dot b.val a.val) (dot c.val a.val) (dot d.val a.val))
  obtain ⟨i,hi⟩ := dI
  obtain ⟨j,hj⟩ := weight_four a b c d x
  let D3 := fun f : C → ℤ => diff d (diff c (diff b f)) x
  let D4 := fun f : C → ℤ => D3 (diff a f)
  have eQ : D4 Q = D3 I - 2*D3 V := by
    dsimp only [D4,D3]; simp only [diff] at dQ ⊢
    simp_rw [dQ]; ring
  have hw (y : C) : 4*H y = W y - 28 + 2*Q y := four_height (ev y)
  have eH : 4*D4 H = D4 W + 2*D4 Q := by
    dsimp only [D4,D3,diff]; simp only [mul_sub,hw]; ring
  change D4 W = 8*j at hj
  change D3 I = 4*i at hi
  have e : D4 H = 2*j+2*i-D3 V := by linarith only [eH,hj,eQ,hi]
  have cast := congrArg (fun k : ℤ => (k:F)) e
  have cv (y : C) : (V y : F)= A y*halfBit y.val := by
    simp [V,I,Q]
  change diff d (diff c (diff b (diff a (fun y : C => (H y:F))))) x = _
  simp only [D4,D3,diff,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    show (2:F)=0 by decide,zero_mul,zero_add,zero_sub,cv] at cast
  have aq := affine_quadratic ev a b c d x
  change diff d (diff c (diff b (fun y : C => A y*halfBit y.val))) x = _ at aq
  simp only [diff] at aq ⊢
  rw [aq] at cast
  rw [dot_comm b.val a.val,dot_comm d.val c.val,dot_comm c.val a.val,
    dot_comm d.val b.val,dot_comm d.val a.val,dot_comm c.val b.val] at cast
  simpa only [show ∀ t : F,-t=t by decide] using cast

theorem height_degree {n} {C : BinaryCode n} (ev : ∀ x : C, 2 ∣ hammingNorm x.val) :
    degreeLE 4 (fun x : C => heightParity x.val) := by
  intro a b c d e x
  exact sub_eq_zero.mpr ((fourth_polarization ev a b c d (x+e)).trans (fourth_polarization ev a b c d x).symm)

end Binary57
