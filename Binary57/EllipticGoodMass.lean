import Binary57.GoodSection
import Binary57.EllipticCuts
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {C:BinaryCode 57}

private theorem N_ge (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (x:C) : 0≤N x := by
  unfold N; split_ifs with q
  · apply Chart.height_nonneg_word hd ev; rintro rfl; simp [halfBit] at q
  · rfl

theorem good_perp_mass (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=0) (c:C) (gc:GoodWord c) : 8≤perpMass N c := by
  obtain ⟨S⟩:=good_section hk ev hr gc
  obtain ⟨qc,p,rep,gd⟩:=gc
  let w (z:Word 6) := if halfBit (S.J z).val=1 then S.J z else S.J z+c
  have peel (z:Word 6) : S.peel (w z)=z := by dsimp only [w]; split <;> simp only [S.left,map_add,S.kernel_c,add_zero]
  have wi : Function.Injective w := fun a b eq => (peel a).symm.trans ((congrArg S.peel eq).trans (peel b))
  let U:=supp (fun z:Word 6=>heightParity (S.J z).val)
  let H:=Finset.univ.filter (fun x:C=>dot x.val c.val=0 ∧ 1≤N x)
  have incl : U.image w⊆H := by
    intro u h; obtain ⟨z,m,rfl⟩:=Finset.mem_image.mp h
    have zf : heightParity (S.J z).val=1 := (Binary60.Low.bitCases _).resolve_left ((mem_supp (f:=fun z:Word 6=>heightParity (S.J z).val)).mp m)
    have nper := (rep (S.J z)).symm.trans (S.perp z)
    have even : halfBit (w z).val=1 := by
      dsimp only [w]; split_ifs with ns
      · exact ns
      · rw [halfBit_add ev,(Binary60.Low.bitCases _).resolve_right ns,qc,S.perp]; decide
    have f : heightParity (w z).val=1 := by dsimp only [w]; split <;> first | exact zf | exact ((gd.2 _ nper).trans zf)
    have pos := N_ge hd ev (w z)
    have e:N (w z)=height (w z).val := by simp [N,even]
    have ne:N (w z)≠0 := by intro zero; rw [e] at zero; rw [heightParity,zero] at f; exact zero_ne_one f
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_,by omega⟩
    dsimp only [w]; split
    · exact S.perp z
    · change dot ((S.J z).val+c.val) c.val=0
      rw [dot_add_left,S.perp,Symplectic.alternating ev,add_zero]
  have lower:=Finset.card_le_card incl; rw [Finset.card_image_of_injective _ wi] at lower
  have card:=S.eight ev
  have le (x:C) : (if x∈H then (1:ℤ) else 0)≤(if dot x.val c.val=0 then N x else 0) := by
    by_cases m:x∈H
    · have b:=Finset.mem_filter.mp m; rw [if_pos m,if_pos b.2.1]; exact b.2.2
    · rw [if_neg m]; split <;> first | exact N_ge hd ev x | rfl
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>le x)
  rw [show (∑ x:C,if x∈H then (1:ℤ) else 0)=(H.card:ℤ) by simp] at sum
  change (H.card:ℤ)≤perpMass N c at sum; change 8≤U.card at card
  omega
end Binary57.Marks
