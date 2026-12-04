import Binary57.PlaneGoodPoint
namespace Binary57.Chart.GoodPoint
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
variable {C:BinaryCode 57} {D:Chart C 6 2} (G:GoodPoint D)

private theorem four_pos (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (y:Word 6) (nz:y≠0) (all:∀ u:Word 2,heightParity (D.word y u).val=1) :
    4≤∑ u:Word 2,D.ht y u := by
  have pos (u:Word 2) : 1≤D.ht y u := by
    have nn:=height_nonneg_word hd ev (D.word y u) (fun h=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h)))
    have v:=all u
    change ((D.ht y u:ℤ):F)=1 at v
    change 0≤D.ht y u at nn
    by_contra! no; have z:D.ht y u=0:=by omega
    rw [z,Int.cast_zero] at v; exact zero_ne_one v
  have e:=Finset.sum_le_sum (s:=Finset.univ) (fun u _=>pos u)
  simpa only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 2)=4 by decide,nsmul_eq_mul,Nat.cast_ofNat,mul_one] using e

 
theorem off_plane (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5 ∨ D.nConst=9)
    (y:Word 6) (perp:D.quotientPair G.z y=0) (ny:y≠0) (neq:y≠G.z) (u:Word 2) :
    heightParity (D.word y u).val=0 := by
  rw [G.f_constant ev y perp u]
  apply (Binary60.Low.bitCases _).resolve_right
  intro bad
  have a:=four_pos (D:=D) hk hd ev y ny (fun u=>(G.f_constant ev y perp u).trans bad)
  have b:=four_pos (D:=D) hk hd ev (y+G.z) (fun e => neq ((add_eq_zero_iff_eq _ _).mp e)) (fun u=>(G.coset_period ev y perp u).trans bad)
  have q : D.qBase (y+G.z)=D.qBase y+1 := by
    unfold qBase; rw [map_add,halfBit_add ev,show halfBit (D.sectionL G.z).val=1 from G.one,show dot (D.sectionL y).val (D.sectionL G.z).val=0 from perp,add_zero]
  have twob : (D.qBase y).val+(D.qBase (y+G.z)).val=1 := by rw [q]; exact (by decide : ∀ a:F,a.val+(a+1).val=1) _
  have h1:=D.heights_plane hk ev ub y; have h2:=D.heights_plane hk ev ub (y+G.z)
  have bound:=D.a_triangle y G.z
  have marks:=G.a_cases m; rcases m with e|e
  · have:=marks.1 e; omega
  · rcases marks.2 e with t|t <;> omega

theorem full_shortened (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5 ∨ D.nConst=9) (y:Word 6) (u:Word 2) (p:D.quotientPair G.z y=0) :
    heightParity (D.word y u).val=if y=0 ∨ y=G.z then 1 else 0 := by
  by_cases z:y=0
  · subst y; rw [G.f_constant ev _ p u,if_pos (Or.inl rfl)]
    change heightParity (D.coords (0:Word 6×Word 2)).val=1; rw [map_zero]
    norm_num [heightParity,height,halfBit]; decide
  · by_cases a:y=G.z
    · subst y; rw [if_pos (Or.inr rfl)]
      have h:=(G.good u).2 0 rfl; rw [zero_add] at h
      exact h.trans (by norm_num [heightParity,height,halfBit]; decide)
    · rw [if_neg (not_or.mpr ⟨z,a⟩)]; exact G.off_plane hk hd ev ub m y p z a u

theorem distinct_pair (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (ub:delta C≠128) (m:D.nConst=5 ∨ D.nConst=9)
    (H:GoodPoint D) (ne:G.p≠H.p) : D.quotientPair G.z H.z=1 := by
  apply (Binary60.Low.bitCases _).resolve_left; intro pair
  have nz:H.z≠0 := by intro eq; have q:=H.one; rw [eq] at q; simp [qBase,halfBit] at q
  have diff:H.z≠G.z := by
    intro eq; apply ne; apply hi; ext x; change x.val G.p=x.val H.p
    rw [←G.rep,←H.rep,eq]
  have h:=G.off_plane hk hd ev ub m H.z pair nz diff 0
  have g:=(H.good 0).2 0 rfl; rw [zero_add,h] at g
  exact zero_ne_one (g.trans (by norm_num [heightParity,height,halfBit]; decide))
end Binary57.Chart.GoodPoint
