import Binary57.Rank36Data
import Binary57.CutMassModel
import Binary57.ScalarFit
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

theorem height36_eq (h:ℕ) (lo:5≤h) (hi:h≤6) :
    ∀ i:Fin 63, cutMass h (point i)=(rankHeight h (i.val+1):ℤ) := by
  interval_cases h <;> decide +kernel

theorem height36_even (h:ℕ) (lo:5≤h) (hi:h≤6) :
    ∀ x:Word 5,(cutMass h (rankSlice h (x,rankBase h)):F)=0 := by
  interval_cases h <;> decide +kernel

theorem height36_odd (h:ℕ) (lo:5≤h) (hi:h≤6) :
    ∀ x:Word 5,rankSlice h (x,rankBase h+1)≠0→
      (cutMass h (rankSlice h (x,rankBase h+1)):F)=1 := by
  interval_cases h <;> decide +kernel

theorem height36_square (h:ℕ) (lo:5≤h) (hi:h≤6):
    (∑ x∈Finset.univ.erase 0,(cutMass h x)^2)=if h=5 then 295 else 300 := by
  rw [←sum_nonzero]
  simp_rw [height36_eq h lo hi]
  interval_cases h <;> decide +kernel

theorem rankHeight_one (h:ℕ) (lo:5≤h) (hi:h≤6):rankHeight h 1=8 := by interval_cases h <;> decide

variable {C:BinaryCode 57} {D:Chart C 6 2}

theorem origin36 {h:ℕ} (M:MassModel D (cutMass h)) (hk:rank C=8)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (m:D.nConst=2*h+1)
    (ξ:Word 2) (nx:ξ≠0) (n:ℕ) (atleast:2*h≤n) (size:(D.group (dotHom ξ)).card=n) :
    (D.halfMass (M.coord 0) ξ:F)=(originParity h n:F) := by
  have mass:D.layerMass 0= -(h:ℤ):=by
    have e:=D.heights_plane hk ev ub 0
    change 2*D.layerMass 0=_ at e
    rw [show D.qBase 0=0 by simp [qBase,halfBit],show D.aConst 0=0 by simp [aConst],m] at e
    norm_num at e; omega
  have o:=M.parity_origin hk ev ub ξ nx
  rw [mass,size] at o
  have j:D.halfMass (M.coord 0) ξ=((n-2*h)/4:ℕ):=by
    omega
  rw [j,Int.cast_natCast]
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
  unfold originParity
  exact (Nat.mod_mod _ _).symm

theorem rank36_price {h n b:ℕ} (M:MassModel D (cutMass h))
    (A:Fit M (rankSlice h) (rankBase h) ξ)
    (lo:5≤h) (hi:h≤6) (sz:(D.group (dotHom ξ)).card=n)
    (reg:A.coeff=mask16 b) (origin:(D.halfMass (M.coord 0) ξ:F)=(originParity h n:F))
    (min3:3≤D.halfMass (M.coord (pt 1)) ξ) (max5:D.halfMass (M.coord (pt 1)) ξ≤5)
    (record:ScalarRecord) (low:ℤ)
    (ok:scalarOK record.table (rankRows h n b) (n:ℤ) record.char low)
    (rows:∀ i:Fin 63,rankActualParity h n b i=(rankRows h n b i).parity) :
    low≤∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ := by
  let j (i:Fin 63):ℕ:=(A.half (point i)).toNat
  have nn (i:Fin 63):0≤A.half (point i)∧ A.half (point i)≤cutMass h (point i):=
    A.nonnegative _ (point_ne i)
  have eq (i:Fin 63):(j i:ℤ)=A.half (point i):=Int.toNat_of_nonneg (nn i).1
  have parity (i:Fin 63):(j i)%2=(rankRows h n b i).parity:=by
    let x:=(rankSlice h).symm (point i)
    have p:(rankSlice h) x=point i:=(rankSlice h).apply_symm_apply _
    rw [←rows i]
    change (j i)%2=(if x.2=rankBase h then poly (mask16 b) x.1 else
      high (mask16 b) x.1+(if h=5 then (originParity h n:F) else 0)).val
    have e:(A.half (point i):F).val=(j i)%2:=by rw [←eq,Int.cast_natCast,ZMod.val_natCast]
    rw [←e]
    by_cases r:x.2=rankBase h
    · rw [if_pos r]
      have k:=A.even_coeff x.1
      have hx:rankSlice h (x.1,rankBase h)=point i:=
        (congrArg (rankSlice h) (Prod.ext rfl r.symm : (x.1,rankBase h)=x)).trans p
      rw [reg,hx] at k
      exact congrArg ZMod.val k
    · rw [if_neg r]
      have side:x.2=rankBase h+1:=
        (by decide : ∀ a b:F,a≠b→a=b+1) _ _ r
      have k:=A.odd_coeff x.1
      have hx:rankSlice h (x.1,rankBase h+1)=point i:=
        (congrArg (rankSlice h) (Prod.ext rfl side.symm : (x.1,rankBase h+1)=x)).trans p
      rw [reg,hx,origin] at k
      have test : (rankBase h=1) ↔ h=5 := by by_cases z:h=5 <;> simp [rankBase,z]
      simpa only [test] using congrArg ZMod.val k
  have legal (i:Fin 63):(rankRows h n b i).admits (j i):=by
    have va := height36_eq h lo hi i
    have hnum:(rankRows h n b i).height=rankHeight h (i.val+1):=rfl
    have cap: j i≤(rankRows h n b i).height:=by have l:=(nn i).2; rw [va,←eq,←hnum] at l; exact_mod_cast l
    unfold ScalarRow.admits
    refine ⟨cap,parity i,?_⟩
    by_cases t:i.val=0
    · have iz:i=0:=Fin.ext t
      subst i
      have x:point (0:Fin 63)=pt 1:=rfl
      have v:cutMass h (point (0:Fin 63))=8:=by
        rw [height36_eq h lo hi]
        exact_mod_cast rankHeight_one h lo hi
      have he:=eq (0:Fin 63)
      have w:=A.orient (point (0:Fin 63))
      rw [v,x] at w
      have hh:(rankRows h n b (0:Fin 63)).height=8:=rankHeight_one h lo hi
      change (3:ℕ)≤j 0 ∧ j 0+3≤(rankRows h n b (0:Fin 63)).height
      rw [hh]
      rw [x] at he
      omega
    · change (if i.val=0 then 3 else 0)≤j i ∧ j i+(if i.val=0 then 3 else 0)≤(rankRows h n b i).height
      simp [t,cap]
  have walsh (p:Fin record.slopes.length) :
      let z:ℤ:=(n:ℤ)+∑ i:Fin 63,record.char p i*(rankRows h n b i).signal (j i)
      0≤z ∧ z≤64:=by
    have valid:=A.walsh (dotHom (pt (record.freq p).val))
    dsimp only at valid ⊢
    rw [←sum_nonzero] at valid
    have same (i:Fin 63):record.char p i*(rankRows h n b i).signal (j i)=
        sign (dotHom (pt (record.freq p).val) (point i))*(4*A.half (point i)-2*cutMass h (point i)):=by
      rw [ScalarRecord.char,char_sign,ScalarRow.signal,eq,height36_eq _ lo hi]
      change sign (dot (pt (record.freq p).val) (point i))*_ = sign (dot (point i) (pt (record.freq p).val))*_
      rw [dot_comm (pt (record.freq p).val) (point i)]
      rfl
    simp only [same]
    simpa only [sz] using valid
  have s:=scalar_sound record.table (rankRows h n b) n record.char low ok j legal walsh
  rw [←sum_nonzero]
  have row(i:Fin 63):(rankRows h n b i).cost (j i)=D.loss (M.coord (point i)) ξ:=by
    have r:=A.loss_eq (point i) (point_ne i)
    rw [height36_eq h lo hi] at r
    simpa only [ScalarRow.cost,rankRows,eq,ite_true] using r
  simpa only [row] using s
end Binary57.LocalPrices
