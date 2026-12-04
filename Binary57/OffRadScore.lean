import Binary57.JointCubicScore
import Binary57.LargeFrequencies
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem sum_off_radical (f:C→ℤ) :
    (∑ x∈Finset.univ.erase (0:C),f x)=
      (∑ z∈Finset.univ.erase (0:Word 6),∑ u:Word 2,f (D.word z u))+
      ∑ u∈Finset.univ.erase (0:Word 2),f (D.word 0 u) := by
  have e:=Equiv.sum_comp D.coords.toEquiv f
  rw [Fintype.sum_prod_type] at e
  change (∑ z:Word 6,∑ u:Word 2,f (D.word z u))=∑ x:C,f x at e
  have a:=Finset.sum_erase_add (s:=Finset.univ) (fun z:Word 6=>∑ u:Word 2,f (D.word z u)) (Finset.mem_univ 0)
  have b:=Finset.sum_erase_add (s:=Finset.univ) (fun u:Word 2=>f (D.word 0 u)) (Finset.mem_univ 0)
  have c:=Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ 0)
  rw [show D.word 0 0=0 from map_zero D.coords] at b
  rw [←a,←b,←c] at e
  omega

noncomputable def rootCube := ∑ u∈Finset.univ.erase (0:Word 2), tval (D.word 0 u).val^3

theorem rootCube_value (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (m:D.nConst=13 ∨ D.nConst=15) :
    D.rootCube=if D.nConst=13 then 29 else 3 := by
  have sum:=D.root_height_sum hk ev (by omega : delta C≠128)
  let u (x:Word 2) (nz:x≠0):Fin 3:=⟨(D.ht 0 x).toNat,by
    have b:=D.large_root_cap hk hd ev hf hi br hr empty (by omega) x nz
    omega⟩
  have h (x:Word 2) (nz:x≠0):((u x nz).val:ℤ)=D.ht 0 x:=
    Int.toNat_of_nonneg (D.large_root_cap hk hd ev hf hi br hr empty (by omega) x nz).1
  have k (x:Word 2):tval (D.word 0 x).val=2*D.ht 0 x+1:=by
    rw [time_at ev,D.q_descends hk ev (by omega),time,
      show D.qBase 0=0 by simp [qBase,halfBit],ZMod.val_zero,Nat.cast_zero,sub_zero]
    rfl
  have spl:(Finset.univ.erase (0:Word 2))={r01,r10,r11}:=by decide
  have f (g:Word 2→ℤ):∑ x∈Finset.univ.erase (0:Word 2),g x=g r01+g r10+g r11:=by
    have r:=Finset.sum_erase_add (s:=Finset.univ) g (Finset.mem_univ 0)
    rw [sum_four] at r; omega
  rw [rootCube,f,k,k,k]
  have check : ∀ a b c:Fin 3,
      let n := (a.val:ℤ)+b.val+c.val
      n=1 ∨ n=0 →
      ((2*(a.val:ℤ)+1)^3+(2*(b.val:ℤ)+1)^3+(2*(c.val:ℤ)+1)^3)=(if n=1 then 29 else 3) := by decide
  let a:=u r01 (by decide); let b:=u r10 (by decide); let c:=u r11 (by decide)
  have z:=check a b c
  dsimp only at z
  rw [h r01 (by decide),h r10 (by decide),h r11 (by decide)] at z
  split
  · rename_i p; exact (z (by omega)).trans (if_pos (by omega))
  · rename_i p; exact (z (by omega)).trans (if_neg (by omega))

theorem eight_score_chart (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44)
    (z:Word 6) (u:Word 2) (tc:tval (D.word z u).val=8) :
    (∑ y∈Finset.univ.erase (0:Word 6),∑ r:Word 2,
      let t:=time (D.qBase y) (D.ht y r)
      t^3+3*S (D.qBase (y+z))*t*(t-1))≤5877-48*(D.layerMass z-5)-D.rootCube := by
  let c:=D.word z u
  have weight:wt c.val=42:=by have h:=weight_t (ev c); change (wt c.val:ℤ)=26+2*tval (D.word z u).val at h; omega
  have bit:halfBit c.val=1:=by rw [halfBit,show hammingNorm c.val=42 from weight]; decide
  have q:D.qBase z=1:=(D.q_descends hk ev (by omega) z u).symm.trans bit
  have ne:z≠0:=by intro e; rw [e,show D.qBase 0=0 by simp [qBase,halfBit]] at q; exact zero_ne_one q
  have cn:c≠0:=fun e=>ne (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))
  obtain ⟨j,hj⟩:=active_bit cn
  have h:=score42_core hk hd ev hf hi top c tc j hj
  have eq:=D.loss_at42 hk ev hf hi br hr empty z ne u tc j hj
  let f (x:C):ℤ:=(tval x.val)^3+3*correction c x
  change (∑ x∈Finset.univ.erase (0:C),f x)≤_ at h
  change products (D.word z u) j=_ at eq
  change _≤5877-24*products (D.word z u) j at h
  rw [D.sum_off_radical f,eq] at h
  have lc (y:Word 6) (r:Word 2):f (D.word y r)=
      let t:=time (D.qBase y) (D.ht y r)
      t^3+3*S (D.qBase (y+z))*t*(t-1) := by
    dsimp only
    have add:D.word y r+c=D.word (y+z) (r+u):=by
      change D.coords (y,r)+D.coords (z,u)=D.coords ((y,r)+(z,u))
      rw [map_add]
    have tim:tval (D.word y r).val=time (D.qBase y) (D.ht y r):=by
      rw [time_at ev,D.q_descends hk ev (by omega)]; rfl
    have par:bitOdd (D.word (y+z) (r+u)).val=S (D.qBase (y+z)):=by
      have b:=odd_sign ev (D.word (y+z) (r+u))
      unfold chi at b
      rw [D.q_descends hk ev (by omega)] at b
      rcases Binary60.Low.bitCases (D.qBase (y+z)) with b'|b' <;>
        simp only [b',S,show sign (0:F)=1 by decide,show sign (1:F)= -1 by decide,one_ne_zero,ite_true,ite_false] at b ⊢ <;> omega
    unfold f correction
    rw [add,par,tim]
    ring
  have roots:(∑ r∈Finset.univ.erase (0:Word 2),f (D.word 0 r))=D.rootCube:=by
    apply Finset.sum_congr rfl
    intro r _
    rw [lc,zero_add,q,show S (1:F)=0 by decide]
    simp only [mul_zero,zero_mul,add_zero]
    rw [time_at ev,D.q_descends hk ev (by omega) 0 r]
    rfl
  rw [roots] at h
  simp only [lc] at h
  dsimp only
  omega
end Binary57.Chart
