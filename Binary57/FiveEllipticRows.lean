import Binary57.FiveEllipticPilot
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem five_rows_all:∀ q:F,∀ a:Fin 5,fibreTest q a:=by unfold fibreTest; decide +kernel

theorem five_row_scores (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44) (even:∀ z,2∣D.aConst z)
    (desc:∀ z u,heightParity (D.word z u).val=heightParity (D.word z 0).val) (z:Word 6) (nz:z≠0):
    (∑ u,third (D.word z u))=(if heightParity (D.word z 0).val=1 then 96 else 0) ∧
    ((∀ u,tval (D.word z u).val≠8) → (∑ u,second (D.word z u))≤0) := by
  choose f coeff using fun u=>D.height_fin hk hd ev ub top z u (fun k=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp k)))
  have coeff' (u:Word 2):height (D.word z u).val=((f u).val:ℤ):=(coeff u).symm
  have times (u:Word 2):tval (D.word z u).val=time (D.qBase z) (f u).val:=by rw [time_at ev,D.q_descends hk ev ub,coeff']
  have common (u:Word 2):(f 0).val%2=(f u).val%2:=by
    have t:=desc z u; unfold heightParity at t; simp only [coeff',Int.cast_natCast] at t
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp t.symm
  have total:=D.even_fv_cases hk hd ev ub m even z nz
  have vv : D.fv z = (↑((f 0).val+(f r01).val+(f r10).val+(f r11).val):ℤ) := by
    unfold fv; rw [sum_four]; simp only [Nat.cast_add,coeff]
  rw [vv] at total
  have t:=five_rows_all (D.qBase z) (f 0) (f r01) (f r10) (f r11) (by rcases total with t|t|⟨q,t⟩; exact Or.inl (by exact_mod_cast t); exact Or.inr (Or.inl (by exact_mod_cast t)); exact Or.inr (Or.inr ⟨q,by exact_mod_cast t⟩)) (common _) (common _) (common _)
  have odd:(heightParity (D.word z 0).val=1) ↔ (f 0).val%2=1:=by
    unfold heightParity; rw [coeff',Int.cast_natCast]; exact ZMod.natCast_eq_natCast_iff _ 1 2
  constructor
  · simp only [sum_four,third,D.q_descends hk ev ub,times,coeff',odd]; exact t.1
  · intro cap
    have reject (u:Word 2):time (D.qBase z) (f u).val≠8:=times u ▸ cap u
    simp only [sum_four,second,D.q_descends hk ev ub,times,coeff']; exact t.2 (reject _) (reject _) (reject _) (reject _)

theorem five_root_scores (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44)
    (desc:∀ z u,heightParity (D.word z u).val=heightParity (D.word z 0).val):
    (∑ u,third (D.word 0 u))= -4752 ∧ (∑ u,second (D.word 0 u))=256:=by
  have q (u:Word 2):halfBit (D.word 0 u).val=0:=(D.q_descends hk ev ub 0 u).trans (by simp [qBase,halfBit])
  have z:D.word 0 0=0:=D.coords.map_zero
  have fz:heightParity (D.word 0 0).val=1:=by rw [z]; norm_num [heightParity,height,halfBit]; decide
  have val (u:Word 2) (nz:u≠0):∃ i:Fin 5,(i.val:ℤ)=D.ht 0 u ∧ i.val%2=1:=by
    obtain ⟨i,he⟩:=D.height_fin hk hd ev ub top 0 u (fun k=>nz (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp k)))
    refine ⟨i,he,?_⟩; have t:=(desc 0 u).trans fz
    change ((D.ht 0 u:ℤ):F)=1 at t; rw [←he,Int.cast_natCast] at t; exact (ZMod.natCast_eq_natCast_iff _ 1 2).mp t
  obtain ⟨a,ha,pa⟩:=val r01 (by decide); obtain ⟨b,hb,pb⟩:=val r10 (by decide); obtain ⟨c,hc,pc⟩:=val r11 (by decide)
  have sum:=D.root_height_sum hk ev ub; rw [m,←ha,←hb,←hc] at sum
  have facts:∀ a b c:Fin 5,a.val%2=1 → b.val%2=1 → c.val%2=1 → a.val+b.val+c.val=5 →
    cubicTerm 0 a+cubicTerm 0 b+cubicTerm 0 c=36 ∧ squareTerm 0 a+squareTerm 0 b+squareTerm 0 c=4:=by decide +kernel
  have nums:=facts a b c pa pb pc (by omega)
  have ta:height (D.word 0 r01).val=(a.val:ℤ):=ha.symm
  have tb:height (D.word 0 r10).val=(b.val:ℤ):=hb.symm
  have tc:height (D.word 0 r11).val=(c.val:ℤ):=hc.symm
  have rz:third (0:C)= -4788 ∧ second (0:C)=252:=by norm_num [third,second,c3,c2,S,scale,tval_zero,height,halfBit]
  simp only [sum_four,z,rz.1,rz.2]
  simp only [third,second,time_at ev,q,ta,tb,tc]
  unfold cubicTerm squareTerm at nums; omega
end Binary57.Chart
