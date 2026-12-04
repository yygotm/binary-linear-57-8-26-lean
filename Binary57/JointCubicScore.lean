import Binary57.EllipticPlaneWeights
import Binary57.MassModel
import Binary57.SixSectionUnits
import Binary57.SingularProduct
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1550000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def correction (c x:C):ℤ:=bitOdd (x+c).val*tval x.val*(tval x.val-1)

private theorem pair_score : ∀ i j:Fin 10,
    let a:ℤ:=i.val
    let b:ℤ:=j.val
    (b%2)*a*(a-1)+(a%2)*b*(b-1)+8*((a/2)*(b/2))≤a*b*(a+b-2) := by decide +kernel

 
theorem score42_core (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (top:∀ x:C,wt x.val≤44)
    (c:C) (time:tval c.val=8) (j:Fin 57) (h:c.val j≠0):
    (∑ x∈(Finset.univ.erase (0:C)),((tval x.val)^3+3*correction c x))≤5877-24*products c j := by
  let U:Finset C:=(Binary58.half C j).erase 0
  let V:Finset C:=Finset.univ.erase 0
  let t (x:C):ℤ:=tval x.val
  let f (x:C):ℤ:=correction c x
  let L (x:C):ℤ:=t x*t (x+c)*(t x+t (x+c)-2)
  have twice (x:C):x+c+c=x:=by rw [add_assoc,twice_codeword,add_zero]
  have test (x:C) (mx:x∈U):f x+f (x+c)+8*(height x.val*height (x+c).val)≤L x:=by
    change x∈(Binary58.half C j).erase 0 at mx
    obtain ⟨a,b⟩:=pair_nonneg (C:=C) hd c x j h mx
    have at1:=weight_t (ev x); have at2:=weight_t (ev (x+c))
    change (wt x.val:ℤ)=26+2*tval x.val at at1
    change (wt (x+c).val:ℤ)=26+2*tval (x+c).val at at2
    have amax:=top x; have bmax:=top (x+c)
    let p:Fin 10:=⟨(t x).toNat,by change (tval x.val).toNat<10; omega⟩
    let q:Fin 10:=⟨(t (x+c)).toNat,by change (tval (x+c).val).toNat<10; omega⟩
    have ep:(p.val:ℤ)=t x:=Int.toNat_of_nonneg a
    have eq:(q.val:ℤ)=t (x+c):=Int.toNat_of_nonneg b
    have ht (x:C):t x/2=height x.val:=by
      have z:=t_split (ev x); unfold bitOdd at z
      change tval x.val/2=height x.val
      omega
    simpa only [ep,eq,ht,t,L,f,correction,bitOdd,twice] using pair_score p q
  have sum:=Finset.sum_le_sum test
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  change (∑ x∈U,(f x+f (x+c)))+8*products c j≤∑ x∈U,L x at sum
  have w := (local_inequality hk hd hf hi ev c j h).1
  change (∑ x∈U,L x)=13*(t c)^2-291*t c+1360+8*Binary60.lines C Finset.univ-
    32*Binary60.lines C (Binary58.outside c.val) at w
  rw [show t c=8 from time] at w
  have cap:=Binary60.lines_nonneg C (Binary58.outside c.val)
  have F0:f 0=0:=by simp [f,correction,bitOdd,time,tval_zero]
  have Fc:f c=56:=by rw [show f c=bitOdd (c+c).val*t c*(t c-1) from rfl,twice_codeword,
      show t c=8 from time,bitOdd,show tval ((0:C).val)= -13 from tval_zero _]; decide
  have split:=split_sum c j h f
  have cut:=Finset.sum_erase_add (s:=Binary58.half C j) (fun x=>f x+f (x+c))
    (show (0:C)∈Binary58.half C j by simp [Binary58.half])
  change (∑ x∈U,(f x+f (x+c)))+(f 0+f (0+c))=_ at cut
  rw [zero_add,F0,Fc,zero_add,←split] at cut
  have cutF:=Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ 0)
  change (∑ x∈V,f x)+f 0=∑ x:C,f x at cutF
  rw [F0,add_zero] at cutF
  have cube:=(shifted_all hk hf hi ev).2.2
  have cut3:=Finset.sum_erase_add (s:=Finset.univ) (fun x:C=>(t x)^3) (Finset.mem_univ 0)
  change (∑ x∈V,(t x)^3)+(t 0)^3 = (∑ x:C,tval x.val^3) at cut3
  rw [cube,show t 0= -13 from tval_zero _] at cut3
  change (∑ x∈V,((t x)^3+3*f x))≤_
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  omega

theorem loss_at42 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (z:Word 6) (nz:z≠0) (u:Word 2) (time:tval (D.word z u).val=8)
    (j:Fin 57) (one:(D.word z u).val j≠0) :
    products (D.word z u) j=2*(D.layerMass z-5) := by
  let c:=D.word z u
  have w:wt c.val=42:=by
    have e:=weight_t (ev c)
    change (wt c.val:ℤ)=26+2*tval (D.word z u).val at e
    rw [time] at e; omega
  have cq:halfBit c.val=1:=by rw [halfBit,show hammingNorm c.val=42 from w]; decide
  have q:D.qBase z=1:=(D.q_descends hk ev (by omega) z u).symm.trans cq
  have product:=D.total_product_at hk ev hf hi br hr empty z nz u j one
  have odd : bitOdd c.val=0:=by change tval (D.word z u).val%2=0; rw [time]; decide
  have h:=t_split (ev c)
  change tval (D.word z u).val=2*D.ht z u+bitOdd c.val at h
  rw [time,odd] at h
  rw [q,ZMod.val_one] at product
  omega
end Binary57.Chart
