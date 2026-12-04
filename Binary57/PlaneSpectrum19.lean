import Binary57.PlaneAuxiliary
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def FT (f:Word 6→ℤ) (t:Word 6):=∑ y,f y*D.pk t y
theorem pk_symm (t u:Word 6) : D.pk t u=D.pk u t:=congrArg sign (dot_comm _ _)
theorem pk_add (s t u:Word 6) : D.pk (s+t) u=D.pk s u*D.pk t u:=by
  simp only [pk,map_add,LinearMap.add_apply,sign_add]

theorem bit_ft (hr:Module.finrank F (radical C)=2) (p t:Word 6) :
    2*(∑ y:Word 6,((D.quotientPair p y).val:ℤ)*D.pk t y)=
      (if t=0 then 64 else 0)-(if p=t then 64 else 0) := by
  have row (y:Word 6) : 2*(((D.quotientPair p y).val:ℤ)*D.pk t y)=D.pk t y-D.pk (p+t) y:=by
    rw [D.pk_add]; have k:2*((D.quotientPair p y).val:ℤ)=1-D.pk p y:=(by decide : ∀ b:F,2*(b.val:ℤ)=1-sign b) _
    linear_combination D.pk t y*k
  have iff:p+t=0 ↔ p=t:=by
    constructor
    · intro e; funext i; have a:=congrFun e i
      exact (by decide : ∀ x y:F,x+y=0 → x=y) _ _ a
    · rintro rfl; funext i; exact (by decide : ∀ x:F,x+x=0) _
  rw [Finset.mul_sum]; simp_rw [row]; rw [Finset.sum_sub_distrib,D.plane_orthogonal hr,D.plane_orthogonal hr]; simp only [iff]

theorem mult_eval_ft (hr:Module.finrank F (radical C)=2) (Y:Word 6→ℤ) (t:Word 6) :
    2*D.FT (D.multEval Y) t=(∑ p,Y p)*(if t=0 then 64 else 0)-64*Y t := by
  unfold FT multEval; simp only [Finset.sum_mul,mul_assoc]; rw [Finset.sum_comm,Finset.mul_sum]
  have distrib (p:Word 6) : 2*(∑ y:Word 6,Y p*(((D.quotientPair p y).val:ℤ)*D.pk t y))=
      Y p*(if t=0 then 64 else 0)-(if p=t then 64*Y p else 0):=by
    rw [←Finset.mul_sum]; have h:=D.bit_ft hr p t
    split_ifs at h ⊢ <;> first | linear_combination Y p*h | ring
  simp_rw [distrib]; rw [Finset.sum_sub_distrib]; simp

theorem ft_qbit (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (t:Word 6) :
    2*D.FT (fun y=>((D.qBase y).val:ℤ)) t=(if t=0 then 64 else 0)+8*D.pq t := by
  have e:=D.plane_gauss hk ev (Or.inr br) t; rw [if_neg (by omega : delta C≠144)] at e
  have id (y:Word 6) : 2*(((D.qBase y).val:ℤ)*D.pk t y)=D.pk t y-D.pq y*D.pk t y:=by
    have b:2*((D.qBase y).val:ℤ)=1-D.pq y:=(by decide : ∀ v:F,2*(v.val:ℤ)=1-sign v) _
    linear_combination D.pk t y*b
  unfold FT; rw [Finset.mul_sum]; simp_rw [id]; rw [Finset.sum_sub_distrib,e,D.plane_orthogonal hr]; ring

theorem aux_ft (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (h:ℕ) (m:D.nConst=2*h+1) (t:Word 6) :
    D.FT D.auxD t=rho h-16*D.signedMarks h t+4*D.pq t+(if t=0 then 32 else 0) := by
  have row (y:Word 6):=(congrArg (·*D.pk t y) (D.aux_point hk ev br hr h m y))
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _=>row y)
  simp only [add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at sum
  have at0:(∑ y,atom (0:Word 6) y*D.pk t y)=1:=by
    simp only [atom,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]; simp [pk,sign]
  rw [at0,mul_one,D.plane_orthogonal hr] at sum
  have a:=D.mult_eval_ft hr (D.signedMarks h) t; rw [D.signed_mass h m] at a
  have b:=D.ft_qbit hk ev br hr t
  change 2*D.FT D.auxD t=D.FT (D.multEval (D.signedMarks h)) t+
    2*D.FT (fun y=>((D.qBase y).val:ℤ)) t-2*(rho h*(if t=0 then 64 else 0))+2*rho h at sum
  split_ifs at a b sum ⊢ <;> linarith

theorem aux_mass19 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (hf:full C) (h:ℕ) (m:D.nConst=2*h+1) (s:D.markSum≠0) : ∑ y,D.auxD y=36+rho h := by
  have e:=D.aux_ft hk ev br hr h m 0; rw [D.signed_zero hr hf s h] at e
  simp [FT,pk,pq,qBase,halfBit,sign] at e; omega

theorem aux_eval19 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (hf:full C) (h:ℕ) (m:D.nConst=2*h+1) (s:D.markSum≠0) (t:Word 6) (nt:t≠0) :
    D.multEval D.auxD t=16+4*((D.qBase t).val:ℤ)+8*D.signedMarks h t := by
  have row (y:Word 6) : 2*(D.auxD y*((D.quotientPair y t).val:ℤ))=D.auxD y-D.auxD y*D.pk t y:=by
    rw [D.pk_symm t y]; have q:2*((D.quotientPair y t).val:ℤ)=1-D.pk y t:=(by decide : ∀ b:F,2*(b.val:ℤ)=1-sign b) _
    linear_combination D.auxD y*q
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _=>row y)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,D.aux_mass19 hk ev br hr hf h m s] at sum
  change 2*D.multEval D.auxD t=36+rho h-D.FT D.auxD t at sum; rw [D.aux_ft hk ev br hr h m t,if_neg nt] at sum
  have q:2*((D.qBase t).val:ℤ)=1-D.pq t:=(by decide : ∀ b:F,2*(b.val:ℤ)=1-sign b) _; omega
end Binary57.Chart
