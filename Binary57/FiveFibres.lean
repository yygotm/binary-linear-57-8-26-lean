import Binary57.FiveMoments
import Binary57.FiveScalar
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)
def fv (z:Word 6) : ℤ:=∑ u,D.ht z u
def res (x:C) : ℤ:=(tval x.val)^3-48*(height x.val)^2
theorem height_fin (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (top:∀ x:C,wt x.val≤44) (z:Word 6) (u:Word 2) (nz:D.word z u≠0) : ∃ i:Fin 5,(i.val:ℤ)=D.ht z u := by
  have l:=height_nonneg_word hd ev _ nz
  have h:=D.ht_point hk ev ub z u; have w:=top (D.word z u)
  have b:=ZMod.val_lt (D.qBase z); change (D.qBase z).val<2 at b
  change 0≤D.ht z u at l
  exact ⟨⟨(D.ht z u).toNat,by omega⟩,Int.toNat_of_nonneg l⟩

theorem even_fv_cases (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5) (even:∀ y,2∣D.aConst y) (z:Word 6) (nz:z≠0) :
    D.fv z=0 ∨ D.fv z=2 ∨ (D.qBase z=1 ∧ D.fv z=4) := by
  have h:=D.heights_plane hk ev ub z; change 2*D.fv z=_ at h
  have bound:=D.a_le z; rw [m] at h bound; obtain ⟨w,e⟩:=even z
  have pos:0≤D.fv z:=Finset.sum_nonneg (fun u _=>height_nonneg_word hd ev _ (fun eq=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp eq))))
  rcases Binary60.Low.bitCases (D.qBase z) with q|q
  · rw [q,ZMod.val_zero] at h; omega
  · rw [q,ZMod.val_one] at h; simp only [q,true_and] ; omega

theorem res_at (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (z:Word 6) (u:Word 2) :
    res (D.word z u)=residual (D.qBase z) (D.ht z u) := by
  rw [res,HyperScores.time_at ev,D.q_descends hk ev ub]; rfl

theorem corner_at (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5) (even:∀ y,2∣D.aConst y) (top:∀ x:C,wt x.val≤44)
    (z:Word 6) (nz:z≠0) :
    4*S (D.qBase z)-64*D.fv z+30*D.singularFibre z≤∑ u,res (D.word z u) ∧
    ((∀ u,D.ht z u≤3) → 16*(∑ u,(D.ht z u)^2)-4*(D.fv z)^2≤24*D.fv z) := by
  have data (u:Word 2):=D.height_fin hk hd ev ub top z u (fun e=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e)))
  choose f val using data
  have v:=D.even_fv_cases hk hd ev ub m even z nz
  have fval:D.fv z=(f 0).val+(f r01).val+(f r10).val+((f r11).val:ℤ):=by
    simp only [fv,sum_four,←val]
  rw [fval] at v
  obtain ⟨a,b⟩:=corner_complete (D.qBase z) (f 0) (f r01) (f r10) (f r11) v
  have sc:D.singularFibre z=scale (D.qBase z) (D.fv z):=rfl
  constructor
  · simpa only [sc,fval,sum_four,D.res_at hk ev ub,←val] using a
  · intro cap; simp_rw [val] at b
    simpa only [fv,sum_four] using b (cap _) (cap _) (cap _) (cap _)
end Binary57.Chart
