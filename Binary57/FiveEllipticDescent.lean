import Binary57.FiveEllipticRows
import Binary57.FiveEllipticTotals
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem lines_at_42 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (top:∀ x:C,wt x.val≤44) (x:C) (time:tval x.val=8):
    25≤Binary60.lines C Finset.univ:=by
  have n:x≠0:=by intro z; subst x; change tval (0:Word 57)=8 at time; rw [tval_zero] at time; omega
  have w:=weight_t (ev x); rw [time] at w
  have ww:wt x.val=42:=by change hammingNorm x.val=42; omega
  have q:halfBit x.val=1:=by unfold halfBit; change hammingNorm x.val=42 at ww; rw [ww]; decide
  have nr:x∉radical C:=fun hx=>one_ne_zero (q.symm.trans (singular_radical_of_unbalanced hk ev (by omega : delta C≠128) hx))
  obtain ⟨j,hj⟩:=active_bit n
  have odd:bitOdd x.val=0:=by norm_num [bitOdd,time]
  have p:=(pair_moments hk hf hi ev x j hj).1
  have both:=nonrad_both hk ev x nr j hj
  have l:=(local_inequality hk hd hf hi ev x j hj).1
  have lb:=(pair_lower hd ev (fun v=>le_trans (top v) (by decide)) x j hj).1
  dsimp only at p l lb
  rw [time] at p l; rw [br,odd] at both; have nn:=Binary60.lines_nonneg C (Binary58.outside x.val); omega

theorem elliptic_five_no_descent (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=5) (top:∀ x:C,wt x.val≤44) (even:∀ y,2∣D.aConst y)
    (desc:∀ z u,heightParity (D.word z u).val=heightParity (D.word z 0).val):False:=by
  let off:=Finset.univ.erase (0:Word 6)
  let f (z:Word 6):F:=heightParity (D.word z 0).val
  have root:=D.five_root_scores hk hd ev (by omega) m top desc
  have rows:=D.five_row_scores hk hd ev (by omega) m top even desc
  have c3:=D.five_wrap third; have c2:=D.five_wrap second
  change (∑ z∈off,∑ u,third (D.word z u))+(∑ u,third (D.word 0 u))=_ at c3
  change (∑ z∈off,∑ u,second (D.word z u))+(∑ u,second (D.word 0 u))=_ at c2
  have totals:=HyperScores.elliptic_totals D hk ev hf hi br hr; rw [m] at totals
  rw [root.1,totals.1] at c3; rw [root.2,totals.2] at c2
  have award (z:Word 6) (hz:z∈off):(∑ u,third (D.word z u))=96*((f z).val:ℤ):=by
    rw [(rows z (Finset.mem_erase.mp hz).1).1]
    change (if f z=1 then 96 else 0)=_; rcases Binary60.Low.bitCases (f z) with z|z <;> rw [z] <;> decide
  rw [Finset.sum_congr rfl award,←Finset.mul_sum] at c3
  have min:=height_on_six D ev hr
  change 8≤(supp f).card at min; rw [Binary60.Low.card_supp] at min
  have mass:(∑ z,((f z).val:ℤ))=(mass f:ℤ):=by simp only [mass,Nat.cast_sum]
  have cut:=Finset.sum_erase_add (s:=Finset.univ) (fun z=>((f z).val:ℤ)) (Finset.mem_univ (0:Word 6))
  change (∑ z∈off,((f z).val:ℤ))+((f 0).val:ℤ)=_ at cut; rw [mass] at cut
  have bit:((f 0).val:ℤ)≤1:=by have e:=(f 0).val_lt; change _<2 at e; omega
  have upper:Binary60.lines C Finset.univ≤24:=by omega
  have no42 (x:C):tval x.val≠8:=fun time=>by have bad:=lines_at_42 hk hd ev hf hi br top x time; omega
  have bounds:=Finset.sum_nonpos (s:=off) (fun z hz=>(rows z (Finset.mem_erase.mp hz).1).2 (fun u=>no42 (D.word z u)))
  omega

theorem elliptic_five_few (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=5) (top:∀ x:C,wt x.val≤44): (nonsing C).card≤2:=by
  by_contra! many
  exact D.elliptic_five_no_descent hk hd ev hf hi br hr m top
    (D.two_force_even hk hd ev hf hi top (by omega) hr (Or.inl m) (by omega)).2
    (D.descend_at_three hk hd ev hf hi top (by omega) many)
end Binary57.Chart
