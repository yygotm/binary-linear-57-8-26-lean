import Binary57.HyperRowData
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)
theorem five_row_data (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44) (many:3≤(nonsing C).card) (z:Word 6) (nz:z≠0) :
    Nonempty (RowData D z) := by
  have qt:=D.q_descends hk ev (by omega)
  have ts (u:Word 2) : tval (D.word z u).val=time (D.qBase z) (D.ht z u) := by rw [HyperScores.time_at ev,qt]; rfl
  have positive (u:Word 2) : 0≤D.ht z u:=height_nonneg_word hd ev _ (fun h=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h)))
  have sum:=D.heights_plane hk ev (by omega) z; have a:=D.a_le z; rw [m] at sum a
  have range (u:Word 2) : 0≤D.ht z u ∧ D.ht z u≤4 := by
    have w:=top (D.word z u); have t:=weight_t (ev (D.word z u)); change hammingNorm _≤44 at w
    have ht:=ts u; unfold time at ht; have v:=(D.qBase z).val_lt; exact ⟨positive u,by omega⟩
  have cap (u:Word 2) : time (D.qBase z) (D.ht z u)≤8 := by
    have single:=Finset.single_le_sum (s:=Finset.univ) (fun i _=>positive i) (Finset.mem_univ u)
    have bound:=(range u).2; rcases Binary60.Low.bitCases (D.qBase z) with q|q
    · rw [q,ZMod.val_zero] at sum; rw [time,q,ZMod.val_zero]; omega
    · rw [time,q,show (1:F).val=1 by decide]; omega
  let f (u:Word 2) : Fin 5:=⟨(D.ht z u).toNat,by have h:=range u; omega⟩
  have fval (u:Word 2) : D.ht z u=((f u).val:ℤ):=(Int.toNat_of_nonneg (range u).1).symm
  refine ⟨⟨f,fval,(fun u=>(fval u) ▸ ts u),?_,?_,(fun u=>(fval u) ▸ cap u)⟩⟩
  · intro u; have d:=D.descend_at_three hk hd ev hf hi top (by omega) many z u
    change ((D.ht z u:ℤ):F)=((D.ht z 0:ℤ):F) at d
    rw [←fval,←fval]; exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mp d.symm
  · have s:=D.heights_plane hk ev (by omega) z; have a:=D.a_le z
    simp_rw [←fval]; rw [m] at s a; omega

end Binary57.Chart
