import Binary57.HyperNinePositive
import Binary57.HyperScores
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
structure RowData (D:Chart C 6 2) (z:Word 6) where
  f : Word 2→Fin 5
  height_at : ∀ u,D.ht z u=(f u).val
  time_at : ∀ u,tval (D.word z u).val=time (D.qBase z) (f u).val
  common : ∀ u,((f 0).val:ℤ)%2=((f u).val:ℤ)%2
  total : (∑ u,((f u).val:ℤ))≤5+2*(D.qBase z).val
  cap : ∀ u,time (D.qBase z) (f u).val≤8

theorem row_data (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (top:∀ x:C,wt x.val≤44) (z:Word 6) (nz:z≠0) :
    Nonempty (RowData D z) := by
  have weight:=D.weight_cap_144 hk hd ev hf hi branch hr (by omega) top
  have qt:=D.q_descends hk ev (by omega)
  have ts (u:Word 2) : tval (D.word z u).val=time (D.qBase z) (D.ht z u) := by rw [HyperScores.time_at ev,qt]; rfl
  have cap (u:Word 2) : time (D.qBase z) (D.ht z u)≤8 := by
    have t:=weight_t (ev (D.word z u)); have w:=weight (D.word z u); rw [←ts]; change hammingNorm _≤42 at w; omega
  have range (u:Word 2) : 0≤D.ht z u ∧ D.ht z u≤4 := by
    have l:=height_nonneg_word hd ev (D.word z u) (fun h=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h)))
    change 0≤D.ht z u at l; have c:=cap u; unfold time at c; have v:=(D.qBase z).val_lt; omega
  let f (u:Word 2) : Fin 5:=⟨(D.ht z u).toNat,by have h:=range u; omega⟩
  have fval (u:Word 2) : D.ht z u=((f u).val:ℤ):=(Int.toNat_of_nonneg (range u).1).symm
  refine ⟨⟨f,fval,(fun u=>(fval u) ▸ ts u),?_,?_,(fun u=>(fval u) ▸ cap u)⟩⟩
  · intro u; have d:=D.nine_descends hk hd ev hf hi branch hr m top z u
    change ((D.ht z u:ℤ):F)=((D.ht z 0:ℤ):F) at d
    rw [←fval,←fval]; exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mp d.symm
  · have s:=D.heights_plane hk ev (by omega) z; have a:=D.a_le z
    simp_rw [←fval]; rw [m] at s a; omega

theorem root_at_nine (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (top:∀ x:C,wt x.val≤44) :
    (∑ u,third (D.word 0 u))= -4752 ∧ (∑ u,second (D.word 0 u))=240 := by
  have zero:D.ht 0 0= -7:=by change height (D.coords (0:Word 6×Word 2)).val= -7; simp [height,halfBit]
  have pos (u:Word 2) (nz:u≠0) : 1≤D.ht 0 u := by
    have h:=D.nine_descends hk hd ev hf hi branch hr m top 0 u
    change ((D.ht 0 u:ℤ):F)=((D.ht 0 0:ℤ):F) at h
    have p:=(ZMod.intCast_eq_intCast_iff' _ _ 2).mp h
    rw [zero] at p
    have n:=height_nonneg_word hd ev (D.word 0 u) (fun e=>nz (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp e)))
    change 0≤D.ht 0 u at n; omega
  have s:=D.root_height_sum hk ev (by omega); rw [m] at s
  have a:=pos r01 (by decide); have b:=pos r10 (by decide); have c:=pos r11 (by decide)
  have va:D.ht 0 r01=1:=by omega
  have vb:D.ht 0 r10=1:=by omega
  have vc:D.ht 0 r11=1:=by omega
  have q (u:Word 2) : halfBit (D.word 0 u).val=0:=(D.q_descends hk ev (by omega) 0 u).trans (by simp [qBase,halfBit])
  have point (u:Word 2) : tval (D.word 0 u).val=time 0 (D.ht 0 u):=by rw [HyperScores.time_at ev,q]; rfl
  have eq (u:Word 2) : height (D.word 0 u).val=D.ht 0 u:=rfl
  simp only [sum_four,third,second,point,q,eq,zero,va,vb,vc]; decide
end Binary57.Chart
