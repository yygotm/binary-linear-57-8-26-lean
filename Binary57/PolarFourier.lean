import Binary57.SelectedWalsh
import Binary57.Moments57
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57}
def K (x y:C) := sign (dot x.val y.val)
noncomputable def transform (f:C→ℤ) (x:C) := ∑ y,f y*K x y

theorem kernel_sym (x y:C) : K x y=K y x := congrArg sign (dot_comm _ _)
theorem kernel_shift (x u y:C) : K (x+u) y=K x y*K u y := by
  change sign (dot (x.val+u.val) y.val)=_; rw [dot_add_left,sign_add]; rfl
theorem kernel_second (x y u:C) : K x (y+u)=K x y*K x u := by
  change sign (dot x.val (y.val+u.val))=_; rw [dot_add_right,sign_add]; rfl

theorem orthogonality (hk:rank C=8) (hr:Module.finrank F (radical C)=0) (u:C) :
    ∑ x:C,K x u=if u=0 then 256 else 0 := by
  let l := (polarMap C u).toAddMonoidHom
  have h : l=0 ↔ u=0 := by
    constructor
    · intro z
      have m : u∈radical C := fun x => DFunLike.congr_fun z x
      rwa [Submodule.finrank_eq_zero.mp hr] at m
    · rintro rfl; ext x; simp [l,polarMap,Binary60.dotLin,dot]
  have e := char_sum l
  rw [card8 hk] at e
  change (∑ x:C,K x u)=if l=0 then _ else 0 at e
  simpa only [h,Nat.cast_ofNat] using e

theorem transform_twice (hk:rank C=8) (hr:Module.finrank F (radical C)=0) (f:C→ℤ) (y:C) :
    transform (transform f) y=256*f y := by
  unfold transform; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  calc
    _=∑ x,f x*∑ a:C,K a (x+y) := by
      apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [kernel_second,kernel_sym y a]; ring
    _=_ := by
      have eq (x:C) : x+y=0 ↔ x=y := by
        constructor
        · intro h; exact Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val h))
        · rintro rfl; exact Subtype.ext ((add_eq_zero_iff_eq _ _).mpr rfl)
      simp [orthogonality hk hr,eq,mul_ite,mul_comm]

theorem transform_pair (f g:C→ℤ) : ∑ x:C,transform f x*g x=∑ x:C,f x*transform g x := by
  unfold transform; simp_rw [Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  rw [kernel_sym y x]; ring

theorem transform_norm (hk:rank C=8) (hr:Module.finrank F (radical C)=0) (f:C→ℤ) :
    ∑ x:C,(transform f x)^2=256*∑ x:C,(f x)^2 := by
  calc
    _=∑ x:C,transform f x*transform f x := by simp [pow_two]
    _=_ := transform_pair f (transform f)
    _=_ := by simp_rw [transform_twice hk hr]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)

 
theorem transform_floor (hk:rank C=8) (hr:Module.finrank F (radical C)=0) (f:C→ℤ) :
    -(16*∑ x:C,(f x)^2)≤∑ x:C,f x*transform f x := by
  have pos := Finset.sum_nonneg (s:=(Finset.univ:Finset C)) (fun x _ => sq_nonneg (16*f x+transform f x))
  have eq (x:C) : (16*f x+transform f x)^2=256*(f x)^2+32*(f x*transform f x)+(transform f x)^2 := by ring
  simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,transform_norm hk hr] at pos; omega
end Binary57.Marks
