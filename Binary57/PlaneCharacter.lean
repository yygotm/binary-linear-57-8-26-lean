import Binary57.PlaneNormal
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
variable {C:BinaryCode 57} (D:Chart C 6 2)
def pq (x:Word 6) := sign (D.qBase x)
def pk (t x:Word 6) := sign (D.quotientPair t x)
noncomputable def outside (z:Word 6) := Finset.univ.filter (fun x=>D.qBase x=0 ∧ D.quotientPair z x=1)

theorem base_add (ev:∀ x:C,2∣wt x.val) (x u:Word 6) :
    D.qBase (x+u)=D.qBase x+D.qBase u+D.quotientPair u x := by
  unfold qBase; rw [map_add,halfBit_add ev]; rfl

theorem plane_orthogonal (hr:Module.finrank F (radical C)=2) (t:Word 6) :
    ∑ x,D.pk t x=if t=0 then 64 else 0 := by
  let l:Word 6→+F:=(D.quotientPair t).toAddMonoidHom
  have iff:l=0 ↔ t=0 := by
    constructor
    · intro e; apply D.quotientPair_inj hr; rw [map_zero]; apply LinearMap.ext; intro x; exact DFunLike.congr_fun e x
    · rintro rfl; apply AddMonoidHom.ext; intro x; change D.quotientPair 0 x=0; rw [map_zero]; rfl
  change (∑ x,sign (l x))=_
  rw [char_sum,iff,show Fintype.card (Word 6)=64 by decide]; split_ifs <;> rfl

theorem plane_gauss (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (branch:delta C=144 ∨ delta C=112)
    (t:Word 6) : (∑ x,D.pq x*D.pk t x)=(if delta C=144 then 8 else -8)*D.pq t := by
  have pt (x:Word 6) : D.pq x*D.pk t x=D.pq (x+t)*D.pq t := by
    unfold pq pk; rw [D.base_add ev]; exact (by decide : ∀ a b c:F,sign a*sign c=sign (a+b+c)*sign b) _ _ _
  simp_rw [pt]; rw [←Finset.sum_mul,show (∑ x,D.pq (x+t))=∑ x,D.pq x from Equiv.sum_comp (Equiv.addRight t) D.pq]
  have h:=D.sign_plane hk ev (by omega); change 4*(∑ x,D.pq x)=_ at h
  congr 1; rcases branch with b|b <;> rw [b] at h ⊢ <;> norm_num <;> omega

theorem outside_fourier (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (branch:delta C=144 ∨ delta C=112) (z t:Word 6) :
    4*(∑ x∈D.outside z,D.pk t x)=(if t=0 then 64 else 0)-(if t+z=0 then 64 else 0)+
    (if delta C=144 then 8 else -8)*(D.pq t-D.pq (t+z)) := by
  have row (x:Word 6) : 4*(if D.qBase x=0 ∧ D.quotientPair z x=1 then D.pk t x else 0)=
      D.pk t x-D.pk (t+z) x+D.pq x*D.pk t x-D.pq x*D.pk (t+z) x := by
    simp only [pq,pk,map_add,LinearMap.add_apply]
    exact (by decide : ∀ q a b:F,4*(if q=0 ∧ b=1 then sign a else 0)=sign a-sign (a+b)+sign q*sign a-sign q*sign (a+b)) _ _ _
  have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>row x)
  simp only [←Finset.mul_sum,←Finset.sum_filter,Finset.sum_sub_distrib,Finset.sum_add_distrib,D.plane_orthogonal hr,D.plane_gauss hk ev branch] at h
  unfold outside; rw [h]; ring

theorem outside_size (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (branch:delta C=144) (z:Word 6) (q:D.qBase z=1) : (D.outside z).card=20 := by
  have h:=D.outside_fourier hk ev hr (Or.inl branch) z 0
  have ne:z≠0:=by intro e; rw [e] at q; simp [qBase,halfBit] at q
  have q0:D.qBase 0=0:=by simp [qBase,halfBit]
  simp [pk,pq,branch,q0,q,ne,sign] at h; omega

theorem outside_column (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (branch:delta C=144) (z t:Word 6) (q:D.qBase z=1) (nt:t≠0) :
    8+2*(D.quotientPair z t).val+(if t=z then 12 else 0)≤
    ∑ y∈D.outside z,(D.quotientPair t y).val := by
  have e:=D.outside_fourier hk ev hr (Or.inl branch) z t
  have point (y:Word 6) : D.pk t y=1-2*((D.quotientPair t y).val:ℤ):=(by decide : ∀ s:F,sign s=1-2*(s.val:ℤ)) _
  let v:=∑ y∈D.outside z,(D.quotientPair t y).val
  have count:(∑ x∈D.outside z,D.pk t x)=20-2*(v:ℤ) := by
    simp only [point,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one,
      D.outside_size hk ev hr branch z q,v,Nat.cast_sum]; rfl
  rw [count,if_neg nt,if_pos branch] at e
  change 8+2*(D.quotientPair z t).val+(if t=z then 12 else 0)≤v
  have gauss:=D.base_add ev t z
  rw [q] at gauss
  by_cases same:t=z
  · subst t; have alt:D.quotientPair z z=0:=Symplectic.alternating ev _
    have zz:z+z=0:=funext (fun i=>CharTwo.add_self_eq_zero (z i))
    have q0:D.qBase 0=0:=by simp [qBase,halfBit]
    have pz:D.pq z= -1:=by rw [pq,q]; decide
    have p0:D.pq 0=1:=by rw [pq,q0]; decide
    rw [zz,pz,p0,if_pos rfl] at e
    rw [alt,if_pos rfl]; change 8+2*0+12≤v; omega
  · have nz:t+z≠0:=fun eq=>same ((add_eq_zero_iff_eq _ _).mp eq)
    rw [if_neg nz] at e
    simp only [pq,gauss] at e
    rw [if_neg same,add_zero]
    have bit := (by decide : ∀ a b:F,sign a-sign (a+1+b)≤2-2*(b.val:ℤ))
    have bound:=bit (D.qBase t) (D.quotientPair z t)
    omega

end Binary57.Chart
