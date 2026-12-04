import Binary57.RootGood
import Binary57.SingularHeight
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C : BinaryCode 57} (D : Chart C 6 2)

 
theorem good_root_period (p : Fin 57) (z : Word 6) (good : ∀ u,Good p (D.word z u))
    (zero : (D.word z 0).val p=0) (x:C) (hx:x.val p=0) (v:Word 2) :
    heightParity (x+D.word 0 v).val=heightParity x.val := by
  let t := D.word z 0
  have g := (good 0).2 x hx
  have g' := (good v).2 (x+t) (by change x.val p+t.val p=0; rw [hx,show t.val p=0 from zero,add_zero])
  have w := D.root_add z 0 v; rw [zero_add] at w
  rw [w] at g'; have eq : x+t+(D.word z 0+D.word 0 v)=x+D.word 0 v := by
    apply Subtype.ext; funext i; exact (by decide : ∀ a b c:F,a+b+(b+c)=a+c) _ _ _
  rw [eq] at g'; exact g'.trans g

theorem positive_mark_size (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ub : delta C≠128) (p : Fin 57) (z : Word 6) (good : ∀ u,Good p (D.word z u))
    (zero : (D.word z 0).val p=0) :
    D.nConst=1 ∨ D.nConst=5 ∨ D.nConst=9 := by
  have pos (v:Word 2) (ne:v≠0) : 0≤D.ht 0 v ∧ (D.ht 0 v)%2=1 := by
    have per := D.good_root_period p z good zero (0:C) rfl v
    rw [zero_add,show heightParity (0:C).val=1 by norm_num [heightParity,height,halfBit]; decide] at per
    change ((D.ht 0 v : ℤ):F)=1 at per
    have par := (ZMod.intCast_eq_intCast_iff' (D.ht 0 v) 1 2).mp (by simpa only [Int.cast_one] using per)
    have lo := height_nonneg_word hd ev (D.word 0 v) (fun e => ne (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp e)))
    change height (D.word 0 v).val % 2=1%2 at par
    change 0≤height (D.word 0 v).val ∧ height (D.word 0 v).val%2=1
    omega
  have a := pos r01 (by decide); have b := pos r10 (by decide); have c := pos r11 (by decide)
  have e := D.root_height_sum hk ev ub; have m := D.root_size hk hd ev ub
  omega

theorem weight_cap_144 (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=144) (dim : Module.finrank F (radical C)=2)
    (large : 9≤D.nConst) (top : ∀ x:C,wt x.val≤44) : ∀ x:C,wt x.val≤42 := by
  have val (u:Word 2) (ne:u≠0) : 0≤D.ht 0 u := height_nonneg_word hd ev _ (fun e =>
    ne (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp e)))
  have e := D.root_height_sum hk ev (by omega)
  have a := val r01 (by decide); have b := val r10 (by decide); have c := val r11 (by decide)
  intro x; have t := top x; have parity := ev x
  suffices w : wt x.val≠44 by omega
  by_cases hr : x∈radical C
  · rw [←D.root_range dim] at hr
    obtain ⟨u,rfl⟩ := hr
    have pt := D.ht_point hk ev (by omega) 0 u
    have q0 : D.qBase 0=0 := by simp [qBase,halfBit]
    rw [q0,ZMod.val_zero] at pt
    change wt (D.word 0 u).val≠44
    intro bad; rw [bad] at pt; norm_num at pt
    have ch : u=0 ∨ u=r01 ∨ u=r10 ∨ u=r11 := (by decide : ∀ u:Word 2,u=0 ∨ u=r01 ∨ u=r10 ∨ u=r11) _
    rcases ch with v|v|v|v
    · rw [v] at bad; change wt (D.coords (0:Word 6×Word 2)).val=44 at bad; simp [wt] at bad
    all_goals rw [v] at pt; omega
  · have m := (D.root_size hk hd ev (by omega)).2.2
    exact no44_offrad_144 hk hd ev hf hi ell (by rw [marked_group D dim]; exact m) x hr

end Binary57.Chart
