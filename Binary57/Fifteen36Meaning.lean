import Binary57.Fifteen36Data
import Binary57.Rank36Meaning
import Binary57.FitRestricted
namespace Binary57.LocalPrices.Fifteen36
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

theorem model : ∀ x:Word 6,cutMass 7 x=w x := by decide +kernel
theorem square : (∑ x∈Finset.univ.erase (0:Word 6),(w x)^2)=303 := by decide +kernel
theorem even_model : ∀ x:Word 5,(w (S (x,1)):F)=0 := by decide +kernel
theorem odd_model : ∀ x:Word 5,x≠0→(w (S (x,0)):F)=1 := by decide +kernel
theorem high_at : S (0,1)=cutU 7 ∧ w (cutU 7)=8 := by decide +kernel
theorem zeroRows : ∀ i,w (S (Rank15.zeros i,1))=0 := by decide +kernel
theorem even_nz (x:Word 5):S (x,1)≠0:=by
  intro h; have t:=S.map_eq_zero_iff.mp h
  exact one_ne_zero (congrArg Prod.snd t)

theorem pt5_of_index : ∀ x:Word 5,pt5 (idx5 x)=x:=by decide +kernel
theorem idx5_small : ∀ x:Word 5,idx5 x<32:=by decide +kernel
theorem pt5_ne : ∀ i:Fin 31,qPoint i≠0:=by decide +kernel
theorem idx5_of_point : ∀ i:Fin 31,idx5 (qPoint i)=i.val+1:=by decide +kernel

def indexEquiv : Fin 31≃{x:Word 5 // x∈(Finset.univ.erase 0:Finset (Word 5))} where
  toFun i:=⟨qPoint i,Finset.mem_erase.mpr ⟨pt5_ne i,Finset.mem_univ _⟩⟩
  invFun x:=⟨idx5 x.val-1,by have r:=idx5_small x.val; omega⟩
  left_inv i:=Fin.ext (by change idx5 (qPoint i)-1=i.val; rw [idx5_of_point]; omega)
  right_inv x:=by
    apply Subtype.ext
    have h:0 < idx5 x.val:=by
      by_contra! z
      have k:=pt5_of_index x.val
      rw [Nat.eq_zero_of_le_zero z] at k
      exact (Finset.mem_erase.mp x.property).1 (k.symm.trans (by decide))
    change pt5 (idx5 x.val-1+1)=x.val
    rw [show idx5 x.val-1+1=idx5 x.val by omega,pt5_of_index]

theorem sum_odd (f:Word 5→ℤ) : (∑ i:Fin 31,f (qPoint i))=∑ x∈Finset.univ.erase 0,f x :=
  (Equiv.sum_comp indexEquiv (fun x=>f x.val)).trans (Finset.sum_coe_sort _ _)

theorem row_height (b:ℕ) (i:Fin 31):(row b i).height=v (idx (S (qPoint i,0))):=
  (by decide +kernel : ∀ j:Fin 31,v (xOdd (j.val+1))=v (idx (S (qPoint j,0)))) i

theorem ch_eq : ∀ p:Fin 32,∀ i:Fin 31,ScalarSeven.ch p.val (i.val+1)=sign (dot (pt5 p.val) (qPoint i)):=by
  decide +kernel

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D w)

 
theorem small_cost (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (ub:delta C≠128)
    (m:D.nConst=15) (ξ:Word 2) (nx:ξ≠0) (size:(D.group (dotHom ξ)).card=14) :
    24 + D.loss (M.coord (cutU 7)) ξ≤∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ := by
  obtain ⟨A⟩:=fit M hk hd ev hi ub S 1 ξ nx (fun x _=>even_model x) (fun x nz=>by
    rw [show (1:F)+1=0 by decide] at nz ⊢
    exact odd_model x (fun z=>nz (show S (x,0)=0 by rw [z]; exact map_zero S)))
  have atOrigin: (D.halfMass (M.coord 0) ξ:F)=0:=by
    have zero:D.layerMass 0= -7:=by
      have hh:=D.heights_plane hk ev ub 0
      change 2*D.layerMass 0=_ at hh
      rw [m,show D.qBase 0=0 by simp [qBase,halfBit],show D.aConst 0=0 by simp [aConst]] at hh
      norm_num at hh; omega
    have q:=M.parity_origin hk ev ub ξ nx
    rw [size,zero] at q
    rw [show D.halfMass (M.coord 0) ξ=0 by omega,Int.cast_zero]
  obtain ⟨i,reg⟩:=Rank15.complete A.coeff (fun j=>by
    have h:=A.nonnegative (S (Rank15.zeros j,1)) (even_nz _)
    rw [zeroRows j] at h
    have d:=A.even_coeff (Rank15.zeros j)
    rw [le_antisymm h.2 h.1,Int.cast_zero] at d
    exact d.symm)
  let b:=Rank15.form i
  obtain ⟨R,ok,par,baseEq⟩:=checked_prices i
  let H:=S.toLinearMap.comp embed
  have HS (x:Word 5):H x=S (x,0):=rfl
  have HI:Function.Injective H:=fun x y h=>congrArg Prod.fst (S.injective h)
  have Hn (x:Word 5) (nz:x≠0):H x≠0:=fun h=>nz (HI (h.trans (map_zero H).symm))
  let j (i:Fin 31):ℕ:=(A.half (H (qPoint i))).toNat
  have eq (i:Fin 31):(j i:ℤ)=A.half (H (qPoint i)):=
    Int.toNat_of_nonneg (A.nonnegative _ (Hn _ (pt5_ne i))).1
  have ht (i:Fin 31):((row b i).height:ℤ)=w (H (qPoint i)):=congrArg Nat.cast (row_height b i)
  have legal (i:Fin 31):(row b i).admits (j i):=by
    have n: A.half (H (qPoint i))≤w (H (qPoint i)):=(A.nonnegative _ (Hn _ (pt5_ne i))).2
    have up:j i≤(row b i).height:=by rw [←eq,←ht] at n; exact_mod_cast n
    have l:=A.odd_coeff (qPoint i)
    simp only [reg,show (1:F)+1=0 by decide,ite_true,atOrigin,add_zero] at l
    rw [←HS,←eq,Int.cast_natCast] at l
    have p:=congrArg ZMod.val l
    rw [ZMod.val_natCast,par i] at p
    exact ⟨up,p,Nat.zero_le _,by change j i+0≤_; simpa only [add_zero] using up⟩
  have walsh (p:Fin R.weights.length):
      let y:ℤ:=14+∑ r:Fin 31,R.char p r*(row b r).signal (j r)
      0≤y ∧ y≤64 := by
    let t:Fin 32:=⟨(R.weights.get p).1%32,Nat.mod_lt _ (by decide)⟩
    have s:=A.restricted H HI (dotHom (pt5 t.val))
    dsimp only at s ⊢
    rw [size,←sum_odd] at s
    have eqrow (k:Fin 31):R.char p k*(row b k).signal (j k)=
        sign (dotHom (pt5 t.val) (qPoint k))*(4*A.half (H (qPoint k))-2*w (H (qPoint k))) := by
      change ScalarSeven.ch t.val (k.val+1)*_ = _
      rw [ch_eq,ScalarRow.signal,eq,ht]
      change sign (dot (pt5 t.val) (qPoint k))*_ = sign (dot (qPoint k) (pt5 t.val))*_
      rw [dot_comm (pt5 t.val) (qPoint k)]
    simp only [eqrow]
    exact s
  have low:=scalar_sound R.table (row b) 14 R.char _ ok j legal walsh
  have loss (i:Fin 31):(row b i).cost (j i)=D.loss (M.coord (H (qPoint i))) ξ:=by
    have e:=A.loss_eq (H (qPoint i)) (Hn _ (pt5_ne i))
    rw [←eq,←ht] at e
    exact e
  simp only [loss] at low
  rw [sum_odd (fun x=>D.loss (M.coord (H x)) ξ)] at low
  have nneg (x:Word 6) (nz:x≠0):0≤D.loss (M.coord x) ξ:=by
    have n:=A.nonnegative x nz
    rw [←A.loss_eq x nz]; exact mul_nonneg n.1 (sub_nonneg.mpr n.2)
  let P (x:Word 5):ℤ:=if w (S (x,1))=2 then ((poly (mask16 b) x).val:ℤ) else 0
  have p0:P 0=0:=by have t:=high_at; simp [P,t.1,t.2]
  have lb (x:Word 5) (_:x∈Finset.univ.erase 0):
      P x≤D.loss (M.coord (S (x,1))) ξ:=by
    by_cases e:w (S (x,1))=2
    · have gram:=A.even_coeff x
      rw [reg] at gram
      rcases Binary60.Low.bitCases (poly (mask16 b) x) with p|p
      · simpa [P,e,p] using nneg _ (even_nz _)
      · have er:D.layerMass (M.coord (S (x,1)))=2:=(M.off _ (even_nz _)).trans e
        have r:=A.orient (S (x,1))
        have k:(D.halfMass (M.coord (S (x,1))) ξ:F)=1:=by
          rcases r with r|r
          · rwa [r,p] at gram
          · rw [r,e,Int.cast_sub,show ((2:ℤ):F)=0 by decide,zero_sub,show ∀ y:F,-y=y by decide,p] at gram
            exact gram
        have e:=D.odd_half_loss hd ev (M.coord.map_ne_zero_iff.mpr (even_nz x)) ξ (by rw [er]) k
        rw [er,show (2:ℤ)-1=1 by decide] at e
        simpa only [P,p,show w (S (x,1))=2 from (M.off _ (even_nz _)).symm.trans er, if_pos, ZMod.val_one, Nat.cast_one] using e
    · simpa only [P,if_neg e] using nneg _ (even_nz _)
  have E := Finset.sum_le_sum lb
  have zb:=Finset.sum_erase_add (s:=Finset.univ) P (Finset.mem_univ 0)
  rw [p0,add_zero,←baseEq] at zb
  rw [zb] at E
  have split :
      (∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ)=
      (∑ x∈Finset.univ.erase 0,D.loss (M.coord (H x)) ξ)+
      (∑ x∈Finset.univ.erase 0,D.loss (M.coord (S (x,1))) ξ)+
      D.loss (M.coord (cutU 7)) ξ := by
    let f (x:Word 6):ℤ:=if x=0 then 0 else D.loss (M.coord x) ξ
    have sum:=Equiv.sum_comp S.toEquiv f
    rw [Fintype.sum_prod_type] at sum
    have off:(∑ x∈Finset.univ.erase 0,f x)=(∑ x:Word 6,f x):=by
      have t:=Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ 0)
      simpa [f] using t
    have two (x:Word 5):(∑ z:F,f (S (x,z)))=f (S (x,0))+f (S (x,1)):=by
      have u : (Finset.univ:Finset F)={0,1}:=by decide
      rw [u,Finset.sum_pair zero_ne_one]
    change (∑ x:Word 5,∑ z:F,f (S (x,z)))=_ at sum
    simp only [two,Finset.sum_add_distrib,←HS] at sum
    have a:=Finset.sum_erase_add (s:=Finset.univ) (fun x=>f (H x)) (Finset.mem_univ 0)
    have c:=Finset.sum_erase_add (s:=Finset.univ) (fun x=>f (S (x,1))) (Finset.mem_univ 0)
    rw [map_zero,show f 0=0 by simp [f],add_zero] at a
    rw [←a,←c,←off,high_at.1] at sum
    have A1:(∑ x∈Finset.univ.erase 0,f (H x))=∑ x∈Finset.univ.erase 0,D.loss (M.coord (H x)) ξ:=
      Finset.sum_congr rfl (fun u mu=>if_neg (Hn _ (Finset.mem_erase.mp mu).1))
    have A2:(∑ x∈Finset.univ.erase 0,f (S (x,1)))=∑ x∈Finset.univ.erase 0,D.loss (M.coord (S (x,1))) ξ:=
      Finset.sum_congr rfl (fun u _=>if_neg (even_nz u))
    have A3:(∑ x∈Finset.univ.erase 0,f x)=∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ:=
      Finset.sum_congr rfl (fun u mu=>if_neg (Finset.mem_erase.mp mu).1)
    rw [A1,A2,A3,show f (cutU 7)=D.loss (M.coord (cutU 7)) ξ from if_neg (by decide)] at sum
    simpa only [add_assoc] using sum.symm
  rw [split]
  omega
end Binary57.LocalPrices.Fifteen36
