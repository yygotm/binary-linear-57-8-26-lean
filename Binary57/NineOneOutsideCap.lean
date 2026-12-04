import Binary57.NineOnePartnerCap
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem outside_gap6 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=9) (six:D.aConst M.G.z=6) (b:F) (y:Word 4):
    D.layerMass (M.e (bits2 b 1,y))-D.layerMass (M.e (bits2 (b+1) 1,y))≤6 := by
  let x:=M.e (bits2 b 1,y)
  let z:=M.e (bits2 (b+1) 1,y)
  have xz:x+M.G.z=z:=by
    rw [←M.image]
    change M.e (bits2 b 1,y)+M.e (xy,0)=_
    rw [←map_add,Prod.mk_add_mk,add_zero,show ∀ b:F,bits2 b 1+xy=bits2 (b+1) 1 by decide]
  have row (i:Fin 57):((D.phase i x).val:ℤ)-(D.phase i z).val≤
      if D.phase i M.G.z=1 then 1 else 0 := by
    rw [←xz,map_add]
    exact (by decide : ∀ a b:F,((a.val:ℤ)-((a+b).val:ℤ))≤(if b=1 then 1 else 0)) _ _
  have h:=Finset.sum_le_sum (s:=D.group 0) (fun i _=>row i)
  rw [Finset.sum_sub_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have c:M.outsideMarks.card=6:=(M.phase_filter_size ev hr).trans six
  have cast (v:Word 6):(∑ i∈D.group 0,((D.phase i v).val:ℤ))=(D.aConst v:ℤ):=(Nat.cast_sum _ _).symm
  rw [cast x,cast z] at h
  change (D.aConst x:ℤ)-(D.aConst z:ℤ)≤(M.outsideMarks.card:ℤ) at h
  rw [c] at h
  have a:=M.origin_plane_val hk ev br m (bits2 b 1) y
  have a':=M.origin_plane_val hk ev br m (bits2 (b+1) 1) y
  have eq : ∀ b:F,anis (bits2 b 1)=anis (bits2 (b+1) 1):=by decide
  rw [eq b] at a
  change D.layerMass x-D.layerMass z≤6
  change D.layerMass x=(D.aConst x:ℤ)-4+2*((anis (bits2 (b+1) 1)+hyp4 y).val:ℤ) at a
  change D.layerMass z=(D.aConst z:ℤ)-4+2*((anis (bits2 (b+1) 1)+hyp4 y).val:ℤ) at a'
  omega

theorem outside_cap40 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=9) (six:D.aConst M.G.z=6) (b:F) (y:Word 4) (r:Word 2) :
    wt (D.word (M.e (bits2 b 1,y)) r).val≤40 := by
  let z:=M.e (bits2 b 1,y)
  have c:=M.outside_partner_cap hk hd ev hf hi br hr m six b y r
  dsimp only at c
  have bq: (D.qBase z).val≤1:=Nat.le_of_lt_succ (D.qBase z).val_lt
  have g:=M.outside_gap6 hk ev br hr m six b y
  have right: (D.layerMass (M.e (bits2 0 1,y))+D.layerMass (M.e (bits2 1 1,y)))=
      D.layerMass z + D.layerMass (M.e (bits2 (b+1) 1,y)) := by
    rcases Binary60.Low.bitCases b with p|p
    · simp [z,p]
    · rw [p,show (1:F)+1=0 by decide]
      simp only [z,p,add_comm]
  rw [right] at c
  change 8*D.ht z r≤20+4*((D.qBase z).val:ℤ)+2*D.layerMass z-
    (D.layerMass z+D.layerMass (M.e (bits2 (b+1) 1,y))) at c
  change D.layerMass z-D.layerMass (M.e (bits2 (b+1) 1,y))≤6 at g
  have l:D.ht z r≤3:=by omega
  have t:=D.ht_point hk ev (by omega) z r
  change wt (D.word z r).val≤40
  omega
end Binary57.Chart.OneProjection
