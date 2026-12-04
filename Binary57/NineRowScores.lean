import Binary57.FiveEllipticRows
import Binary57.JointHalfLoss
import Binary57.NineSupportStructure
import Binary57.EllipticPlaneWeights
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem nine_cap42 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) : ∀ x:C,wt x.val≤42 := by
  intro x
  have up:=top x
  have even:=ev x
  by_contra! b
  have w:wt x.val=44:=by omega
  have t:=(D.elliptic_weight44 hk hd ev hf hi br hr (by omega) x w).2.1
  omega

noncomputable def highFrame (z:Word 6):ℤ:=
  if z∈D.goodSupport ∧ D.layerMass z=6 then 1 else 0
noncomputable def timeCount (t:ℤ) (x:C):ℤ:=if tval x.val=t then 1 else 0

private def nineRow (q:F) (a b c d:Fin 5):Prop :=
  let v := a.val+b.val+c.val+d.val
  let u : ℤ := if a.val%2=1 then 1 else 0
  let g : ℤ := if a.val%2=1 ∧ v=6 then 1 else 0
  let e : Fin 5→ℤ := fun p=>if time q p.val=8 then 1 else 0
  let t : Fin 5→ℤ := fun p=>if time q p.val=2 then 1 else 0
  (v≤4+2*q.val) → (q=0→a.val≤3 ∧ b.val≤3 ∧ c.val≤3 ∧ d.val≤3) →
  a.val%2=b.val%2 → a.val%2=c.val%2 → a.val%2=d.val%2 →
  cubicTerm q a+cubicTerm q b+cubicTerm q c+cubicTerm q d=48*u*(1+q.val)-48*g ∧
  squareTerm q a+squareTerm q b+squareTerm q c+squareTerm q d= -16*u+16*g+32*(e a+e b+e c+e d) ∧
  t a+t b+t c+t d=4*u*q.val-g ∧
  (a.val%2=1→(v:ℤ)+4-2*q.val=8-2*q.val+2*g)

private instance (q:F) (a b c d:Fin 5):Decidable (nineRow q a b c d):=by
  dsimp only [nineRow]
  infer_instance

private theorem nine_table : ∀ q:F,∀ a b c d:Fin 5,nineRow q a b c d := by decide +kernel

theorem nine_row_scores (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤42) (even:∀ z,2∣D.aConst z)
    (desc:∀ z u,heightParity (D.word z u).val=heightParity (D.word z 0).val) (z:Word 6) (nz:z≠0) :
    let U : ℤ := if z∈D.goodSupport then 1 else 0
    (∑ u,third (D.word z u))=48*U*(1+(D.qBase z).val)-48*D.highFrame z ∧
    (∑ u,second (D.word z u))= -16*U+16*D.highFrame z+32*(∑ u,timeCount 8 (D.word z u)) ∧
    (∑ u,timeCount 2 (D.word z u))=4*U*(D.qBase z).val-D.highFrame z ∧
    (z∈D.goodSupport→(D.aConst z:ℤ)=8-2*(D.qBase z).val+2*D.highFrame z) := by
  dsimp only
  choose f coeff using fun u=>D.height_fin hk hd ev ub (fun x=>(top x).trans (by decide)) z u
    (fun k=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp k)))
  have ht (u:Word 2):D.ht z u=((f u).val:ℤ):=(coeff u).symm
  have H (u:Word 2):height (D.word z u).val=((f u).val:ℤ):=ht u
  have times (u:Word 2):tval (D.word z u).val=time (D.qBase z) (f u).val:=by rw [time_at ev,D.q_descends hk ev ub,H]
  have same (u:Word 2):(f 0).val%2=(f u).val%2:=by
    have t:=desc z u; unfold heightParity at t; simp only [H,Int.cast_natCast] at t
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp t.symm
  have hsum:=D.heights_plane hk ev ub z
  change 2*D.layerMass z=_ at hsum
  rw [m] at hsum
  have ae:D.aConst z≤8:=by
    have e:=even z
    have l:D.aConst z≤9:=by
      rw [←D.site_weight m z,wt,norm_eq_sum]
      have t:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin 9) _=>Nat.le_of_lt_succ ((D.siteEval m z i).val_lt))
      simpa using t
    omega
  have mass: D.layerMass z=((f 0).val+(f r01).val+(f r10).val+(f r11).val:ℤ):=by
    rw [layerMass,sum_four,ht,ht,ht,ht]
  have vc:(f 0).val+(f r01).val+(f r10).val+(f r11).val≤4+2*(D.qBase z).val:=by omega
  have lim (u:Word 2) (q:D.qBase z=0):(f u).val≤3:=by
    have w:=D.ht_point hk ev ub z u
    rw [q,ZMod.val_zero,ht] at w
    have b:=top (D.word z u)
    omega
  have o:z∈D.goodSupport ↔ (f 0).val%2=1:=by
    rw [goodSupport,Binary60.Low.mem_supp]
    unfold heightParity
    rw [H,Int.cast_natCast]
    have r:∀ a:F,a≠0 ↔ a=1:=by decide
    rw [r,show (1:F)=((1:ℕ):F) by rfl,ZMod.natCast_eq_natCast_iff]
    rfl
  have t := nine_table (D.qBase z) (f 0) (f r01) (f r10) (f r11)
  unfold nineRow at t
  have ans:=t vc (fun q=>⟨lim _ q,lim _ q,lim _ q,lim _ q⟩) (same _) (same _) (same _)
  have m6:(D.layerMass z=6) ↔ (f 0).val+(f r01).val+(f r10).val+(f r11).val=6:=by rw [mass]; omega
  simp only [sum_four,third,second,timeCount,D.q_descends hk ev ub,times,H,highFrame,o,m6,cubicTerm,squareTerm] at ans ⊢
  exact ⟨ans.1,ans.2.1,ans.2.2.1,fun h=>by have s:=ans.2.2.2 h; omega⟩
end Binary57.Chart
