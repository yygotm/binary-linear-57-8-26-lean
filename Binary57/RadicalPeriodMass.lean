import Binary57.RadicalOddTime
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option linter.constructorNameAsVariable false
variable {C:BinaryCode 57}

theorem radical32_pair_products (hk:rank C=8)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (u0:singularTotal C=35) (c:C) (rad:c∈radical C) (wc:wt c.val=32)
    (j:Fin 57) (hj:c.val j≠0) :
      (∑ x∈(Binary58.half C j).erase 0,height x.val*height (x+c).val)=15 := by
  let P:Finset C:=(Binary58.half C j).erase 0
  let K (x:C):ℤ:=tval x.val*bitOdd x.val
  let O (x:C):ℤ:=bitOdd x.val*bitOdd (x+c).val
  let T (x:C):ℤ:=tval x.val*tval (x+c).val
  let H (x:C):ℤ:=height x.val*height (x+c).val
  have tc:tval c.val=3:=by unfold tval; change hammingNorm c.val=32 at wc; omega
  have oc:bitOdd c.val=1:=by unfold bitOdd; rw [tc]; decide
  have row (x:C):T x=4*H x+(K x+K (x+c))-O x := by
    have a:=t_split (ev x)
    have b:=t_split (ev (x+c))
    have w:bitOdd (x+c).val=bitOdd x.val:=(rad_matching ev c rad oc x).symm
    unfold T H K O
    rw [a,b,w]
    ring
  have eval:(∑ x∈P,T x)=4*(∑ x∈P,H x)+(∑ x∈P,(K x+K (x+c)))-(∑ x∈P,O x):=by
    rw [Finset.sum_congr rfl (fun x _=>row x),Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  have p:=(pair_moments hk hf hi ev c j hj).1
  change (∑ x∈P,T x)=240-19*tval c.val at p
  rw [tc] at p
  have odds:=rad_both ev c rad oc j hj
  change 2*(∑ x∈P,O x)=_ at odds
  rw [br] at odds
  have all:=Chart.sum_odd_time ev
  change (∑ x:C,K x)=_ at all
  rw [u0,br] at all
  have sp:=split_sum c j hj K
  have cut:=Finset.sum_erase_add (Binary58.half C j) (fun x=>K x+K (x+c))
    (by simp [Binary58.half] : (0:C)∈_)
  change (∑ x∈P,(K x+K (x+c)))+(K 0+K (0+c))=_ at cut
  have k0:K 0= -13:=by norm_num [K,bitOdd,tval_zero]
  have kc:K c=3:=by simp [K,tc,oc]
  rw [zero_add,k0,kc,←sp,all] at cut
  change (∑ x∈P,H x)=15
  omega

private theorem odd_bit_le_product (u v:ℤ) (nu:0≤u) (nv:0≤v) (par:u%2=v%2) :
    u%2≤u*v := by
  by_cases o:u%2=0
  · rw [o]; exact mul_nonneg nu nv
  · have u1:1≤u:=by omega
    have v1:1≤v:=by omega
    have a:u%2=1:=by omega
    rw [a]
    exact one_le_mul_of_one_le_of_one_le u1 v1

private theorem height_nonneg_from_t {x:Word 57} (even:2∣wt x) (t:0≤tval x):0≤height x := by
  have v:=t_split even
  unfold bitOdd at v
  omega

theorem radical32_period_mass (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (u0:singularTotal C=35) (c:C) (rad:c∈radical C) (wc:wt c.val=32)
    (period:∀ x:C,heightParity (x+c).val=heightParity x.val) :
    mass (fun x:C=>heightParity x.val)≤32 := by
  have cn:c≠0:=by intro h; rw [h] at wc; simp [wt] at wc
  obtain ⟨j,hj⟩:=active_bit cn
  let S:Finset C:=(Binary58.half C j).erase 0
  let g (x:C):ℤ:=(heightParity x.val).val
  have G (x:C):g x=height x.val%2:=ZMod.val_intCast _
  have stable (x:C):g (x+c)=g x:=congrArg (fun a:F=>(a.val:ℤ)) (period x)
  have bound (x:C) (hx:x∈S):g x≤height x.val*height (x+c).val := by
    change x∈(Binary58.half C j).erase (0:C) at hx
    have h:=Binary57.pair_nonneg hd c x j hj hx
    have a:=height_nonneg_from_t (x:=x.val) (ev x) h.1
    have b:=height_nonneg_from_t (x:=(x+c).val) (ev (x+c)) h.2
    rw [G]
    exact odd_bit_le_product _ _ a b ((G x).symm.trans ((stable x).symm.trans (G (x+c))))
  have K:=Finset.sum_le_sum (s:=S) bound
  have cost:=radical32_pair_products hk ev hf hi br u0 c rad wc j hj
  change (∑ x∈S,height x.val*height (x+c).val)=15 at cost
  rw [cost] at K
  have z:g 0=1:=by rw [G,Submodule.coe_zero]; decide
  have sp:=split_sum c j hj g
  simp only [stable,←two_mul,←Finset.mul_sum] at sp
  have cut:=Finset.sum_erase_add (Binary58.half C j) g
    (by simp [Binary58.half] : (0:C)∈_)
  change (∑ x∈S,g x)+g 0=_ at cut
  rw [z] at cut
  have massEq:(mass (fun x:C=>heightParity x.val):ℤ)=∑ x:C,g x:=Nat.cast_sum _ _
  omega

end Binary57.Marks
