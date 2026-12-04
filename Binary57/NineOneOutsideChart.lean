import Binary57.NineOneNumericCoordinates
import Binary57.NineOneGapCounts
import Binary57.NineOneOutsideParity
import Binary57.NineOneOutsideCap
namespace Binary57.NineOneAggregate
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open Chart.OneProjection Chart.OneProjection.AffineOmega
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

def halfSum (h:F→Word 2→Fin 5) (b:F):ℕ := ∑ r:Word 2,(h b r).val

def halfGap (h:F→Word 2→Fin 5):ℕ :=
  (halfSum h 0 - halfSum h 1)+(halfSum h 1 - halfSum h 0)

structure OutsideChart {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D) where
  t:Fin 2
  A:Aff
  alpha:F
  d:ℕ
  d12:d=1 ∨ d=2
  h:Fin 16→F→Word 2→Fin 5
  heights:∀ w b r,((h w b r).val:ℤ)=D.ht (M.e (bits2 b 1,A.eval (bits4 w))) r
  form:∀ w b,D.qBase (M.e (bits2 b 1,A.eval (bits4 w)))=1+hyp4 (normalLin (bits4 w))
  sum:∀ w,halfSum (h w) 0+halfSum (h w) 1=mass t w.val
  parity:∀ w b,halfSum (h w) b % 2=alpha.val
  bound:∀ w b r,8*((h w b r).val:ℤ)≤20+4*(q w.val:ℤ)+2*(halfSum (h w) b:ℤ)-(mass t w.val:ℤ)
  gapBound:∀ w,halfGap (h w)≤6-2*d
  gap4:(Finset.univ.filter (fun w:Fin 16=>halfGap (h w)=4)).card=(if d=1 then 2 else 0)
  cap:∀ w b r,(h w b r).val≤3

theorem bit_q : ∀ b:F,(1+b).val=1-b.val := by decide

theorem makeOutsideChart {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (top:∀ x:C,wt x.val≤44) : Nonempty (OutsideChart M) := by
  obtain ⟨i,j,marks,ai,aj,ij,qi,qj,ni,nj,nij⟩:=M.inner_marks hk ev hf hi br hr m six
  obtain ⟨t,B,form,ib,jb⟩:=AffineOmega.normalize _ _ ni nj nij
  let A:Aff:=B.after ⟨normal,0⟩
  have law (w:Fin 16):A.eval (bits4 w)=B.eval (normalLin (bits4 w)):=by
    rw [Aff.after_eval]
    change B.eval (normalLin (bits4 w)+0)=_
    rw [add_zero]
  let y (w:Fin 16):Word 4:=A.eval (bits4 w)
  let z (w:Fin 16) (b:F):Word 6:=M.e (bits2 b 1,y w)
  have nz (w:Fin 16) (b:F):z w b≠0:=fun e=>
    (by decide : ∀ b:F,bits2 b 1≠0) b (congrArg Prod.fst (M.e.map_eq_zero_iff.mp e))
  choose h H using fun w b r=>D.height_fin hk hd ev (by omega) top (z w b) r
    (fun e=>nz w b (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e)))
  have hsum (w:Fin 16) (b:F):(halfSum (h w) b:ℤ)=D.layerMass (z w b):=by
    simp only [halfSum,Nat.cast_sum,H,layerMass]
  have Q (w:Fin 16) (b:F):D.qBase (z w b)=1+hyp4 (normalLin (bits4 w)):=by
    change D.qBase (M.e (bits2 b 1,A.eval (bits4 w)))=_
    rw [M.form,law,form,(by decide : ∀ b:F,anis (bits2 b 1)=1)]
  have Qv (w:Fin 16) (b:F):(D.qBase (z w b)).val=q w.val:=by
    rw [Q,bit_q,numeric_q,q]
  have massEq (w:Fin 16):halfSum (h w) 0+halfSum (h w) 1=mass t w.val:=by
    have eq:=M.half_block_mass hk ev br hr m six i j marks ai aj ij qi qj 1 (y w)
    have a:=numeric_t t w
    change D.layerMass (z w 0)+D.layerMass (z w 1)=_ at eq
    change _=2*(((insideBit (M.P i).2 (A.eval (bits4 w)) 1).val:ℤ)+
      (insideBit (M.P j).2 (A.eval (bits4 w)) 1).val)+
      (if (1:F)=0 then 0 else 4*((1+hyp4 (A.eval (bits4 w))).val:ℤ)) at eq
    rw [law,ib,jb,form,bit_q,numeric_q,if_neg one_ne_zero] at eq
    rw [←hsum,←hsum,←Nat.cast_add,←Nat.cast_add,a] at eq
    have e:((halfSum (h w) 0+halfSum (h w) 1:ℕ):ℤ)=(mass t w.val:ℤ):=by
      rw [eq]
      cases h:pairDiff t with
      | mk a b =>
        simp only [mass,h,Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,q]
        ring
    exact_mod_cast e
  obtain ⟨alpha,_,hp⟩:=M.outside_half_parity hk ev br hr m
  have parity (w:Fin 16) (b:F):halfSum (h w) b % 2=alpha.val:=by
    have e:=hp b (y w)
    change (D.layerMass (z w b):F)=alpha at e
    rw [←hsum,Int.cast_natCast] at e
    simpa only [ZMod.val_natCast] using congrArg ZMod.val e
  have eqGap (w:Fin 16):(halfGap (h w):ℤ)=M.gap (y w):=by
    unfold halfGap gap
    change ((_+_ :ℕ):ℤ)=|D.layerMass (z w 0)-D.layerMass (z w 1)|
    rw [←hsum,←hsum]
    by_cases b:halfSum (h w) 1≤halfSum (h w) 0
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  obtain ⟨d12,gapBd,gapNum⟩:=M.gap_counts hk hd ev hf hi br hr m six
  refine ⟨⟨t,A,alpha,M.doubleCount,d12,h,H,Q,massEq,parity,?_,?_,?_,?_⟩⟩
  · intro w b r
    have e:=M.outside_partner_cap hk hd ev hf hi br hr m six b (y w) r
    change 8*D.ht (z w b) r≤20+4*((D.qBase (z w b)).val:ℤ)+2*D.layerMass (z w b)-
      (D.layerMass (z w 0)+D.layerMass (z w 1)) at e
    rw [←H, Qv,←hsum,←hsum,←hsum,←Nat.cast_add,massEq] at e
    exact e
  · intro w
    have e:=gapBd (y w)
    rw [←eqGap] at e
    omega
  · let E:Fin 16≃Word 4:=labels.trans A.toEquiv
    have law' (w:Fin 16):E w=y w:=rfl
    rw [←gapNum,←Fintype.card_subtype,←Fintype.card_subtype]
    apply Fintype.card_congr (E.subtypeEquiv (fun w=>?_))
    rw [law',←eqGap]
    exact_mod_cast (Iff.rfl : halfGap (h w)=4 ↔ halfGap (h w)=4)
  · intro w b r
    have c:=M.outside_cap40 hk hd ev hf hi br hr m six b (y w) r
    change wt (D.word (z w b) r).val≤40 at c
    have e:=D.ht_point hk ev (by omega) (z w b) r
    rw [←H,Qv] at e
    have q1:q w.val≤1:=by unfold q; omega
    omega
end Binary57.NineOneAggregate
