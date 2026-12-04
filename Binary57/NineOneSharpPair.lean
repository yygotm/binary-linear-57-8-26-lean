import Binary57.NineOneOutsideCap
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem single_mark_bit (ev:∀ x:C,2∣wt x.val) (b p:F) (y:Word 4) (u:Word 2):
    (D.word (M.e (bits2 b p,y)) u).val M.G.p=p:=by
  rw [M.G.zero_at ev,←M.image,D.anis_split_pair ev M.e M.form]
  exact (by decide : ∀ b p:F,∀ y:Word 4,qPair xy (bits2 b p)+wPair 0 y=p) b p y

theorem peak_inside (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=9) (six:D.aConst M.G.z=6)
    (c:C) (wt42:wt c.val=42) :
    c.val M.G.p=0 ∧ c∉radical C ∧ halfBit c.val=1 ∧ lambda c= -5 ∧
      ∀ j:Fin 57,c.val j≠0→products c j=0 := by
  obtain ⟨⟨z,r⟩,rfl⟩:=D.coords.surjective c
  obtain ⟨⟨a,y⟩,rfl⟩:=M.e.surjective z
  let b:=a 0
  let p:=a 1
  have eq:a=bits2 b p:=by funext i; fin_cases i <;> rfl
  simp only [show a=bits2 b p from eq] at wt42 ⊢
  have bit:=M.single_mark_bit ev b p y r
  have p0:p=0:=(Binary60.Low.bitCases p).resolve_right (fun h=>by
    have q:=M.outside_cap40 hk hd ev hf hi br hr m six b y r
    rw [h] at wt42
    change wt (D.word (M.e (bits2 b 1,y)) r).val=42 at wt42
    omega)
  rw [p0] at wt42 bit ⊢
  let z:=M.e (bits2 b 0,y)
  let c:=D.word z r
  have w0:wt c.val=42:=wt42
  have nt:tval c.val=8:=by unfold tval; change hammingNorm c.val=42 at w0; omega
  have qo:halfBit c.val=1:=by
    unfold halfBit
    change hammingNorm c.val=42 at w0
    rw [w0]
    decide
  have hh:D.ht z r=4:=by
    have h:=four_height (ev c)
    change 4*D.ht z r=(wt c.val:ℤ)-28+2*(halfBit c.val).val at h
    rw [w0,qo,ZMod.val_one] at h
    omega
  have yn:y≠0:=by
    intro e
    rcases Binary60.Low.bitCases b with b0|b1
    · have sz:z=0:=by unfold z; rw [e,b0,show (bits2 0 0,(0:Word 4))=0 by decide,map_zero]
      by_cases r0:r=0
      · rw [sz,r0,show D.ht 0 0= -7 by
          change height (D.coords (0:Word 6×Word 2)).val= -7
          simp [height,halfBit]] at hh
        omega
      · rw [sz,M.nine_one_root_heights hk hd ev br m r r0] at hh
        omega
    · have sz:z=M.G.z:=by unfold z; rw [e,b1,show bits2 1 0=xy by decide,M.image]
      rw [sz,M.nine_one_axis_heights hk ev br m six] at hh
      omega
  have zn (a:F):M.e (bits2 a 0,y)≠0:=fun h=>yn (congrArg Prod.snd (M.e.map_eq_zero_iff.mp h))
  have notrad:c∉radical C:=by
    rw [←D.root_range hr]
    rintro ⟨x,k⟩
    exact zn b ((congrArg Prod.fst (D.coords.injective k)).symm)
  obtain ⟨i,j,marks,ai,aj,ij,ei,ej,ni,nj,nij⟩:=M.inner_marks hk ev hf hi br hr m six
  have mass:=M.half_block_mass hk ev br hr m six i j marks ai aj ij ei ej 0 y
  simp only [ite_true,add_zero] at mass
  have top:(D.layerMass (M.e (bits2 0 0,y))+D.layerMass (M.e (bits2 1 0,y)))≤4:=by
    have i: (insideBit (M.P i).2 y 0).val≤1:=Nat.le_of_lt_succ (ZMod.val_lt _)
    have j: (insideBit (M.P j).2 y 0).val≤1:=Nat.le_of_lt_succ (ZMod.val_lt _)
    omega
  have non (a:F) (u:Word 2):0≤D.ht (M.e (bits2 a 0,y)) u:=
    height_nonneg_word hd ev _ (fun h=>zn a (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h)))
  have mx:D.layerMass z≤4:=by
    have q (a:F):0≤D.layerMass (M.e (bits2 a 0,y)):=Finset.sum_nonneg (fun u _=>non a u)
    rcases Binary60.Low.bitCases b with k|k
    · have n:=q 1
      rw [show z=M.e (bits2 0 0,y) from by unfold z; rw [k]]
      omega
    · have n:=q 0
      rw [show z=M.e (bits2 1 0,y) from by unfold z; rw [k]]
      omega
  have mn:D.ht z r≤D.layerMass z:=Finset.single_le_sum (fun u _=>non b u) (Finset.mem_univ r)
  have quad:D.qBase z=1:=(D.q_descends hk ev (by omega) z r).symm.trans qo
  have f:=D.heights_plane hk ev (by omega) z
  change 2*D.layerMass z=_ at f
  rw [quad,ZMod.val_one,m] at f
  have a6:D.aConst z=6:=by omega
  have la:=lambda_counts c
  have ac:ones (selected C) c=D.aConst z:=by
    rw [marked_group D hr]
    unfold ones aConst
    apply Finset.sum_congr rfl
    intro i mi
    rw [D.eval,(Finset.mem_filter.mp mi).2,AddMonoidHom.zero_apply,add_zero]
  rw [M.only,Finset.card_singleton,ac,marked_group D hr] at la
  change lambda c=((D.nConst:ℤ)-2*1-2*D.aConst z+4*ones {M.G.p} c) at la
  have o:ones {M.G.p} c=0:=by
    simp only [ones,Finset.sum_singleton]
    rw [bit,ZMod.val_zero]
  have l5:lambda c= -5:=by rw [m,a6,o] at la; omega
  refine ⟨bit,notrad,qo,l5,fun j hj=>?_⟩
  have e:=product_identity hk hf hi ev (by omega) c notrad j hj
  have o:bitOdd c.val=0:=by unfold bitOdd; rw [nt]; decide
  rw [nt,o,l5,show gamma C= -32 by rw [gamma,br]; decide] at e
  change products c j=0
  omega

end Binary57.Chart.OneProjection
