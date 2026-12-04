import Binary57.RootGoodBounds
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C : BinaryCode 57} (D : Chart C 6 2)

theorem root_not_44 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (unbalanced:delta C≠128) (dim:Module.finrank F (radical C)=2) (large:9≤D.nConst)
    (x:C) (hr:x∈radical C) : wt x.val≠44 := by
  have val (u:Word 2) (ne:u≠0) : 0≤D.ht 0 u := height_nonneg_word hd ev _ (fun e =>
    ne (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp e)))
  have e := D.root_height_sum hk ev (by omega)
  have a := val r01 (by decide); have b := val r10 (by decide); have c := val r11 (by decide)
  rw [←D.root_range dim] at hr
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

theorem offrad_44_lambda (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=112)
    (x:C) (nr:x∉radical C) (w:wt x.val=44) : lambda x≤ -13 := by
  have nz : x≠0 := by rintro rfl; simp [wt] at w
  obtain ⟨j,hj⟩ := active_bit nz
  have eq := product_identity hk hf hi ev (by omega) x nr j hj
  have pos := product_nonneg hd ev x j hj
  have t : tval x.val=9 := by unfold tval; rw [show hammingNorm x.val=44 from w]; decide
  have o : bitOdd x.val=1 := by rw [bitOdd,t]; decide
  have g : gamma C= -32 := by rw [gamma,ell]; decide
  rw [g,t,o] at eq; omega

theorem elliptic_weight44 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=112)
    (hr:Module.finrank F (radical C)=2) (large:9≤D.nConst) (x:C) (w:wt x.val=44) :
    x∉radical C ∧ 13≤D.nConst ∧ lambda x≤ -13 := by
  have nr : x∉radical C:=fun h=>D.root_not_44 hk hd ev (by omega) hr large x h w
  have cap:=offrad_44_lambda hk hd ev hf hi ell x nr w
  have lo := Finset.sum_le_sum (s:=selected C) (fun (i:Fin 57) _ =>
    (by decide : ∀ a b:F,(-1:ℤ)≤sign a*sign b) (halfBit (rep C i).val) (x.val i))
  change (∑ _i∈selected C,(-1:ℤ))≤lambda x at lo
  simp only [Finset.sum_const,nsmul_eq_mul,mul_neg, mul_one,marked_group D hr] at lo
  change -(D.nConst:ℤ)≤lambda x at lo
  exact ⟨nr,by omega,cap⟩

theorem elliptic_44_at_singulars (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=112)
    (hr:Module.finrank F (radical C)=2) (large:9≤D.nConst) (empty:nonsing C=∅)
    (x:C) (w:wt x.val=44) :
    (D.nConst=13 ∧ ones (selected C) x=13) ∨ (D.nConst=15 ∧ 14≤ones (selected C) x) := by
  have cap:=D.elliptic_weight44 hk hd ev hf hi ell hr large x w
  have h:=lambda_counts x
  have le:=ones_le (selected C) x
  simp only [empty,Finset.card_empty,ones,Finset.sum_empty,Nat.cast_zero,mul_zero,sub_zero,add_zero] at h
  change lambda x=((selected C).card:ℤ)-2*(ones (selected C) x:ℤ) at h
  have size:(selected C).card=D.nConst:=by rw [marked_group D hr]; rfl
  rw [size] at h le; obtain ⟨odd,_,bound⟩:=D.root_size hk hd ev (by omega); omega
end Binary57.Chart
