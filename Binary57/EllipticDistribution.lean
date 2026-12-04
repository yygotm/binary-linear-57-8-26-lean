import Binary57.EllipticBuckets
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57}

 
theorem distribution13 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) :
    let A:=A57 C; let j:=A 4; let d:=A 7; let e:=A 9
    j≤1 ∧ A 0=108+j ∧ A 1=75-j-d-3*e ∧ A 2=28-2*j ∧ A 3=9+2*j+3*d+8*e ∧
      A 5=35-j-3*d-6*e ∧ A 6=0 ∧ A 8=0 := by
  dsimp only
  let U:=Finset.univ.erase (0:C)
  have off:U.card=255:=by simp [U,Finset.card_erase_of_mem,card8 hk]
  have s0:=bucket_sum hd ev top (fun _=> (1:ℤ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at s0; change (U.card:ℤ)=_ at s0; rw [off] at s0
  have s1:=bucket_congr hd ev top (fun i=>(i:ℤ)) (fun x:C=>tval x.val)
    (fun x nz=>(index_meaning hd ev top x nz).2.1)
  have s2:=bucket_congr hd ev top (fun i=>(i:ℤ)^2) (fun x:C=>(tval x.val)^2)
    (fun x nz=>congrArg (·^2) (index_meaning hd ev top x nz).2.1)
  have so:=bucket_congr hd ev top (fun i=>(i:ℤ)%2) (fun x:C=>bitOdd x.val)
    (fun x nz=>congrArg (·%2) (index_meaning hd ev top x nz).2.1)
  have sn:=bucket_congr hd ev top nScalar N (N_at_index hd ev top)
  have cut (f:C→ℤ): (∑ x∈U,f x)+f 0=∑ x:C,f x:=Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have c1:=cut (fun x:C=>tval x.val); have c2:=cut (fun x:C=>(tval x.val)^2)
  have co:=cut (fun x:C=>bitOdd x.val); have cn:=cut N
  have zt:tval (0:C).val= -13:=tval_zero 57
  have zn:N (0:C)=0:=by simp [N,halfBit]
  have zo:bitOdd (0:C).val=1:=by norm_num [bitOdd,tval_zero]
  change (∑ x∈U,tval x.val)=_ at s1; change (∑ x∈U,(tval x.val)^2)=_ at s2
  change (∑ x∈U,bitOdd x.val)=_ at so; change (∑ x∈U,N x)=_ at sn
  rw [s1,zt,(shifted_all hk hf hi ev).1] at c1; rw [s2,zt,(shifted_all hk hf hi ev).2.1] at c2
  rw [so,zo,bitOdd_sum ev,ell] at co; rw [sn,zn,N_total hk ev hf hi ell hr,empty,Finset.card_empty] at cn
  obtain ⟨j,out6,out8⟩:=bucket_limits hk hd ev hf hi ell hr empty top
  norm_num [Finset.sum_range_succ,nScalar,out6,out8] at s0 c1 c2 co cn
  exact ⟨j,by omega,by omega,by omega,by omega,by omega,out6,out8⟩
end Binary57.Marks
