import Binary57.SixGramTransfer
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57}

theorem twice_codeword (x:C):x+x=0:=by
  apply Subtype.ext; funext i; exact (by decide : ∀ v:F,v+v=0) (x.val i)

theorem slice_roundtrip (c d e:C) (cd:dot c.val d.val=1) (ce:dot c.val e.val=1) (ev:∀ x:C,2∣wt x.val)
    (x:Slice c d cd) :
    sliceProject c d cd ev (sliceProject c e ce ev x.val (slice_mem.mp x.property).1).val
        (slice_mem.mp (sliceProject c e ce ev x.val (slice_mem.mp x.property).1).property).1=x:=by
  apply Subtype.ext
  have xd:dot x.val.val d.val=0:=(slice_mem.mp x.property).2
  change x.val+dot x.val.val e.val • c+dot (x.val+dot x.val.val e.val • c).val d.val • c=x.val
  rcases Binary60.Low.bitCases (dot x.val.val e.val) with z|z
  · simp only [z,zero_smul,add_zero,xd]
  · simp only [z,one_smul,Submodule.coe_add,dot_add_left,xd,zero_add,cd,add_assoc]; rw [twice_codeword c,add_zero]

def sliceEquiv (c d e:C) (cd:dot c.val d.val=1) (ce:dot c.val e.val=1) (ev:∀ x:C,2∣wt x.val):
    Slice c d cd ≃ Slice c e ce where
  toFun x:=sliceProject c e ce ev x.val (slice_mem.mp x.property).1
  invFun x:=sliceProject c d cd ev x.val (slice_mem.mp x.property).1
  left_inv:=slice_roundtrip c d e cd ce ev
  right_inv:=slice_roundtrip c e d ce cd ev

theorem mass_unit {X:Type*} [Fintype X] [DecidableEq X] (f:X→ℤ) (nn:∀ x,0≤f x) (mt:(∑ x,f x)=1):
    ∃ x,∀ t,f t=atom x t := by
  obtain ⟨x,lo⟩:=extract_one f nn (by omega)
  have m:(∑ t,(f t-atom x t))=0:=by rw [Finset.sum_sub_distrib,mt,atom_sum]; decide
  exact ⟨x,fun t=>sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _=>sub_nonneg.mpr (lo i))).mp m t (Finset.mem_univ _))⟩

def sliceBits (c d:C) (cd:dot c.val d.val=1) (e:C) (x:Slice c d cd):F:=
  heightParity x.val.val*(halfBit x.val.val+dot x.val.val e.val)

theorem six_slice_unit (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (six:(nonsing C).card=6)
    (c d e:C) (cd:dot c.val d.val=1) (ce:dot c.val e.val=1) (gc:c∈goods C) (ge:e∈goods C) :
    ∃ u:Slice c d cd,∀ x,sliceBits c d cd e x=if x=u then 1 else 0:=by
  let S:=Slice c d cd; let E:=Slice c e ce; let j:=sliceEquiv c d e cd ce ev
  let R (v:C):ℤ:=if dot v.val c.val=0 ∧ dot v.val e.val=0 then L v else 0
  obtain ⟨a,atomEq⟩:=mass_unit R (fun v=>by dsimp [R]; split <;> first | exact L_nonneg hd ev v | rfl)
      (six_cross hk hd ev hf hi ell hr six gc ge ce).1
  have hp:a∈E:=by apply slice_mem.mpr; by_contra nz; have z:=atomEq a; simp [R,atom,nz] at z
  let v:E:=⟨a,hp⟩; let u:=j.symm v
  refine ⟨u,fun x=>?_⟩
  let y:=j x
  have coords:y.val=x.val+dot x.val.val e.val • c:=rfl
  have cperp:= (slice_mem.mp x.property).1
  obtain ⟨qc,p,rep,g⟩:=in_goods gc
  have f:heightParity y.val.val=heightParity x.val.val:=by
    rw [coords]; rcases Binary60.Low.bitCases (dot x.val.val e.val) with b|b
    · rw [b,zero_smul,add_zero]
    · rw [b,one_smul]; exact g.2 x.val ((rep _).symm.trans cperp)
  have q:halfBit y.val.val=halfBit x.val.val+dot x.val.val e.val:=by
    rw [coords]; rcases Binary60.Low.bitCases (dot x.val.val e.val) with b|b
    · rw [b,zero_smul,add_zero,add_zero]
    · rw [b,one_smul,halfBit_add ev,qc,cperp,add_zero]
  have lm (z:C):(L z:F)=heightParity z.val*halfBit z.val:=by
    unfold L N; rcases Binary60.Low.bitCases (halfBit z.val) with b|b <;> simp only [b,zero_ne_one,ite_false,ite_true,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_zero,show (2:F)=0 by decide,zero_mul,add_zero,mul_one,mul_zero,heightParity]
  have loc:=atomEq y.val
  change (if dot y.val.val c.val=0 ∧ dot y.val.val e.val=0 then L y.val else 0)=_ at loc
  rw [if_pos (slice_mem.mp y.property)] at loc
  have eq:y.val=a ↔ x=u:=by
    change (j x).val=v.val ↔ x=j.symm v
    exact (show (j x).val=v.val ↔ j x=v from ⟨Subtype.ext,congrArg Subtype.val⟩).trans j.eq_symm_apply.symm
  unfold sliceBits; rw [←f,←q,←lm,loc]; unfold atom; by_cases hit:x=u
  · rw [if_pos (eq.mpr hit),if_pos hit,Int.cast_one]
  · rw [if_neg (fun e=>hit (eq.mp e)),if_neg hit,Int.cast_zero]
end Binary57.Marks
