import Binary57.FifteenHighCut
import Binary57.SingularProduct
import Binary57.NineRowScores
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem large_cap42 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9 ∨ D.nConst=11 ∨ D.nConst=13 ∨ D.nConst=15)
    (top:∀ x:C,wt x.val≤44) : ∀ x:C,wt x.val≤42 := by
  rcases m with nine|later
  · exact D.nine_cap42 hk hd ev hf hi br hr nine top
  intro x
  have t:=top x
  have e:=ev x
  by_contra! h
  have w:wt x.val=44:=by omega
  obtain ⟨⟨z,u⟩,rfl⟩:=D.coords.surjective x
  change wt (D.word z u).val=44 at w
  have q:D.qBase z=0:=by
    rw [←D.q_descends hk ev (by omega) z u,halfBit,show hammingNorm (D.word z u).val=44 from w]
    decide
  have k:D.ht z u=4:=by
    have a:=D.ht_point hk ev (by omega) z u
    rw [w,q,ZMod.val_zero] at a
    omega
  have nu:D.word z u≠0:=by intro v; rw [v] at w; simp [wt] at w
  by_cases zz:z=0
  · subst z
    have ur:u≠0:=fun eq=>nu (eq ▸ D.coords.map_zero)
    have a:=D.large_root_cap hk hd ev hf hi br hr empty (by omega) u ur
    omega
  · obtain ⟨j,jj⟩:=active_bit nu
    have b:=D.total_product_at hk ev hf hi br hr empty z zz u j jj
    have p:=product_nonneg hd ev (D.word z u) j jj
    have hh:=D.heights_plane hk ev (by omega) z
    change 2*D.layerMass z=_ at hh
    rw [q,ZMod.val_zero] at b hh
    have al:=D.a_le z
    have ac:=CutGeometry.late_cap_on_singular C D hk hd ev hf hi br hr empty top z zz q
    rcases later with m|m|m
    · omega
    · have h:=ac.1 m
      omega
    · have h:=ac.2 m
      omega
end Binary57.Chart
