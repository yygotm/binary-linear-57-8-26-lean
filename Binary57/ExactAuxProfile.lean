import Binary57.MarkSumMembership
import Binary57.NonzeroMarkProfile
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem exact_pair_cost (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (empty:nonsing C=∅) (h:ℕ) (lo:4≤h) (up:h≤7) (m:D.nConst=2*h+1) (hs:D.markSum≠0) :
    (∑ y,chooseTwo (D.auxD y))=(if h=4 then 5 else 6)+2*((D.qBase D.markSum).val:ℤ) := by
  rcases Binary60.Low.bitCases (D.qBase D.markSum) with q|q
  · have mem:=D.mark_sum_membership hk hd ev hf hi br hr empty h lo up m hs q
    have r:=D.pair_cost_formula hk ev br hr hf hi empty h m hs
    dsimp only at r
    rw [q,ZMod.val_zero,Nat.cast_zero,mem] at r
    rw [q,ZMod.val_zero,Nat.cast_zero]
    interval_cases h <;> norm_num [eps,rho,markCorrection] at r ⊢ <;> omega
  · have r:=(D.pair_cost_range hk ev br hr hf hi empty h lo up m hs).1 q
    rw [q,ZMod.val_one,Nat.cast_one]
    change (∑ y,chooseTwo (D.auxD y))=_ at r
    rw [r]
    split <;> decide

theorem excess_support_profile (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (empty:nonsing C=∅) (h:ℕ) (lo:4≤h) (up:h≤7) (m:D.nConst=2*h+1) (hs:D.markSum≠0)
    (massA:mass (D.auxG h)=24 ∨ mass (D.auxG h)=28) :
    let n:=((if h=4 then 38 else 40)-(mass (D.auxG h):ℤ))/2
    (∑ y,D.excess y)=n ∧ (∀ x,D.excess x=0 ∨ D.excess x=1) ∧
      (mass (D.auxG h)=24→D.qBase D.markSum=1 ∧ ∑ y∈supp (D.auxG h),D.excess y=0) := by
  dsimp only
  let t:=∑ y,D.excess y
  let p:=∑ y,chooseTwo (D.auxD y)
  let q:ℤ:=(D.qBase D.markSum).val
  have non (x:Word 6):0≤D.excess x:=by
    change 0≤D.auxD x/2
    have a:=D.aux_nonnegative hd ev x
    omega
  have bin (x:Word 6):0≤D.excess x*(D.excess x-1):=by
    by_cases e:D.excess x=0
    · rw [e,zero_mul]
    · exact mul_nonneg (non x) (by have z:=non x; omega)
  have bsum:=Finset.sum_nonneg (s:=Finset.univ) (fun x _=>bin x)
  have bint:=Finset.sum_nonneg (s:=supp (D.auxG h)) (fun x _=>non x)
  have cost:=D.aux_cost20 hk ev br hr hf h m hs
  change 2*t=36+rho h+((D.auxG h 0).val:ℤ)-(mass (D.auxG h):ℤ) ∧
      2*((∑ x,D.excess x*(D.excess x-1))+(∑ x∈supp (D.auxG h),D.excess x))=p-t at cost
  have g0:36+rho h+((D.auxG h 0).val:ℤ)=if h=4 then 38 else 40:=by
    interval_cases h <;> norm_num [auxG,rho,aConst,qBase,halfBit] <;> decide
  rw [g0] at cost
  have exact_p:p=(if h=4 then 5 else 6)+2*q:=D.exact_pair_cost hk hd ev br hr hf hi empty h lo up m hs
  have qlo:0≤q:=by positivity
  have qhi:q≤1:=by have r:=(D.qBase D.markSum).val_lt; omega
  have bound:p-t≤2:=by
    rcases massA with z|z <;> rw [z] at cost <;> split_ifs at cost exact_p <;> omega
  have bits (x:Word 6):D.excess x=0 ∨ D.excess x=1:=by
    by_contra! z
    have nz:2≤D.excess x:=by have z':=non x; omega
    have le:=Finset.single_le_sum (f:=fun y=>D.excess y*(D.excess y-1)) (fun y _=>bin y) (Finset.mem_univ x)
    have u:D.excess x*(D.excess x-1)≥2:=by
      nlinarith [mul_nonneg (show 0≤D.excess x-2 by omega) (show 0≤D.excess x-1 by omega)]
    omega
  change t=_ ∧ _ ∧ _
  refine ⟨by rcases massA with z|z <;> rw [z] at cost ⊢ <;> split_ifs at cost ⊢ <;> omega,bits,fun z=>?_⟩
  have eq:q=1:=by rw [z] at cost; split_ifs at cost exact_p <;> omega
  have v:D.qBase D.markSum=1:=by
    rcases Binary60.Low.bitCases (D.qBase D.markSum) with a|a
    · rw [show q=0 by simp [q,a]] at eq
      omega
    · exact a
  have exact_b:p=t:=by rw [z] at cost; rw [eq] at exact_p; split_ifs at cost exact_p <;> omega
  exact ⟨v,by omega⟩

end Binary57.Chart
