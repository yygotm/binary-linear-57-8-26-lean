import Binary57.AuxiliaryBias
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem eval_decomposition (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (h:ℕ) (m:D.nConst=2*h+1) (p:Word 6):
    D.multEval D.auxD p=D.multEval (fun y=>((D.auxG h y).val:ℤ)) p+2*D.multEval D.excess p:=by
  have row (x:Word 6):D.auxD x*((D.quotientPair x p).val:ℤ)=((D.auxG h x).val:ℤ)*((D.quotientPair x p).val:ℤ)+2*(D.excess x*((D.quotientPair x p).val:ℤ)):=by
    by_cases z:x=0
    · subst x; simp
    · have par:=congrArg (fun t:F=>(t.val:ℤ)) (D.aux_parity hk ev br hr h m x z)
      change ((D.auxD x:F).val:ℤ)=((D.auxG h x).val:ℤ) at par; rw [ZMod.val_intCast] at par
      have t:D.auxD x=((D.auxG h x).val:ℤ)+2*D.excess x:=by change _=_+2*(D.auxD x/2); omega
      linear_combination ((D.quotientPair x p).val:ℤ)*t
  unfold multEval; simp_rw [row]; rw [Finset.sum_add_distrib,←Finset.mul_sum]

 
theorem nonzero_unbalanced (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (h:ℕ) (lh:4≤h) (uh:h≤7) (m:D.nConst=2*h+1)
    (hs:D.markSum≠0) : mass (D.auxG h)≠32:=by
  intro mg
  let g:=D.auxG h; let b:=D.excess; let W:=D.FT (fun x=>sign (g x)); let Z:=D.signedMarks h
  have nn (x:Word 6):0≤b x:=by change 0≤D.auxD x/2; have a:=D.aux_nonnegative hd ev x; omega
  have bz:b 0=0:=by simp [b,excess,auxD]
  have sm:(∑ y,b y)=3 ∨ (∑ y,b y)=4:=by
    have e:=(D.aux_cost20 hk ev br hr hf h m hs).1
    change 2*(∑ y,b y)=36+rho h+((D.auxG h 0).val:ℤ)-↑(mass (D.auxG h)) at e
    rw [mg] at e
    have at0:36+rho h+((D.auxG h 0).val:ℤ)=if h=4 then 38 else 40:=by
      rcases (show h=4 ∨ h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl|rfl <;> simp [auxG,rho,aConst,qBase,halfBit] <;> decide
    rw [at0] at e; split_ifs at e <;> omega
  have wt0:D.multEval b 0=0:=by simp [multEval]
  have ar (p:Word 6) (np:p≠0):8*D.multEval b p=16*((D.qBase p).val:ℤ)+32*Z p-W p:=by
    have a:=D.aux_eval19 hk ev br hr hf h m hs p np
    rw [D.eval_decomposition hk ev br hr h m p] at a
    have d:=D.balanced_eval hr g mg p np
    change D.multEval (fun x=>((g x).val:ℤ)) p+2*D.multEval b p=16+4*((D.qBase p).val:ℤ)+8*Z p at a
    change 4*D.multEval (fun x=>((g x).val:ℤ)) p=64+W p at d; omega
  have even (p:Word 6):2∣D.multEval b p:=by
    by_cases np:p=0
    · subst p; rw [wt0]; exact dvd_zero _
    · have eq:=ar p np; obtain ⟨v,ve⟩:=D.balanced_six hr g (D.aux_quadratic ev h) mg p
      change W p=16*v at ve; omega
  have bias (p:Word 6) (zero:W p=0):D.biasBit b p=0:=by
    by_cases np:p=0
    · subst p; simp [biasBit,wt0,qBase,halfBit]
    · have eq:=ar p np; rw [zero] at eq
      have w:D.multEval b p/2=((D.qBase p).val:ℤ)+2*Z p:=by omega
      unfold biasBit; rw [w]; simp only [Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,
        show (2:F)=0 by decide,zero_mul,add_zero,ZMod.natCast_zmod_val,show ∀ a:F,a+a=0 by decide]
  have l:=D.bias_large hr g (D.aux_quadratic ev h) mg b bias
  have u:=D.bias_small ev hr b nn bz sm even; omega
end Binary57.Chart
