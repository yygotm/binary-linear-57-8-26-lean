import Binary57.NineRowScores
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1650000
variable {C:BinaryCode 57}

private theorem pair_row : ∀ x y:Fin 9,
    let a:ℤ:=x.val
    let b:ℤ:=y.val
    let h:=a*b-a%2*(b%2)
    h≤2*((if a=2 then (1:ℤ) else 0)+(if b=2 then 1 else 0))+
      (a*b*(a+b-2)-h) := by decide +kernel

theorem many_twos_at_42 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (top:∀ x:C,wt x.val≤42) (ln:Binary60.lines C Finset.univ≤25)
    (c:C) (w:tval c.val=8) : 32≤∑ x:C,timeCount 2 x := by
  have cn:c≠0:=by
    intro z
    rw [z,show tval (0:C).val= -13 from tval_zero _] at w
    omega
  have cq:halfBit c.val=1:=by
    have t:=weight_t (ev c)
    have ww:hammingNorm c.val=42:=by omega
    rw [halfBit,ww]; decide
  have nonrad:c∉radical C:=fun h=>one_ne_zero (cq.symm.trans
    (singular_radical_of_unbalanced hk ev (by omega : delta C≠128) h))
  obtain ⟨j,hj⟩:=active_bit cn
  let U:Finset C:=(Binary58.half C j).erase 0
  let t (x:C):ℤ:=tval x.val
  let P (x:C):ℤ:=t x*t (x+c)
  let O (x:C):ℤ:=bitOdd x.val*bitOdd (x+c).val
  let L (x:C):ℤ:=P x*(t x+t (x+c)-2)
  let A (x:C):ℤ:=timeCount 2 x+timeCount 2 (x+c)
  have test (x:C) (mx:x∈U):P x-O x≤2*A x+(L x-(P x-O x)):=by
    change x∈(Binary58.half C j).erase 0 at mx
    obtain ⟨l,r⟩:=pair_nonneg (C:=C) hd c x j hj mx
    have hi1:=weight_t (ev x); have hi2:=weight_t (ev (x+c))
    have ma:=top x; have mb:=top (x+c)
    change (wt x.val:ℤ)=26+2*tval x.val at hi1
    change (wt (x+c).val:ℤ)=26+2*tval (x+c).val at hi2
    let a:Fin 9:=⟨(t x).toNat,by change (tval x.val).toNat<9; omega⟩
    let b:Fin 9:=⟨(t (x+c)).toNat,by change (tval (x+c).val).toNat<9; omega⟩
    have aa:(a.val:ℤ)=t x:=Int.toNat_of_nonneg l
    have bb:(b.val:ℤ)=t (x+c):=Int.toNat_of_nonneg r
    simpa only [aa,bb,P,O,L,A,t,bitOdd,timeCount] using pair_row a b
  have inequality:=Finset.sum_le_sum test
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at inequality
  have u:= (pair_moments hk hf hi ev c j hj).1
  change (∑ x∈U,P x)=240-19*t c at u
  rw [show t c=8 from w] at u
  have o:=nonrad_both hk ev c nonrad j hj
  have o0:bitOdd c.val=0:=by rw [bitOdd,w]; decide
  change 2*(∑ x∈U,O x)=(delta C:ℤ)-64-2*bitOdd c.val at o
  rw [br,o0] at o
  have ell:=(local_inequality hk hd hf hi ev c j hj).1
  change (∑ x∈U,L x)=13*(t c)^2-291*t c+1360+8*Binary60.lines C Finset.univ-32*Binary60.lines C (Binary58.outside c.val) at ell
  rw [show t c=8 from w] at ell
  have nn:=Binary60.lines_nonneg C (Binary58.outside c.val)
  have cut:=Finset.sum_erase_add (s:=Binary58.half C j) A (show (0:C)∈Binary58.half C j by simp [Binary58.half])
  change (∑ x∈U,A x)+A 0=∑ x∈Binary58.half C j,A x at cut
  have Az:A 0=0:=by simp [A,timeCount,w,tval_zero]
  rw [Az,add_zero,←split_sum c j hj (timeCount 2)] at cut
  omega
end Binary57.Chart
