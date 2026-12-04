import Binary57.EllipticProfile
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57}
def Az (x:C):ℤ:=57-2*(wt x.val:ℤ)
noncomputable def Bn (x:C):ℤ:=28-2*auxWeight x
noncomputable def source4 (i:Fin 4) (x:C):ℤ:=![Z57 x,N x,Az x,Bn x] i
noncomputable def target4 (i:Fin 4) (x:C):ℤ:=![Az x,Bn x,256*Z57 x,256*N x] i

theorem transform4 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) (i:Fin 4) (u:C) :
    transform (source4 i) u=target4 i u := by
  have z:transform Z57=Az (C:=C):=by
    funext x; change transform (colMass C Finset.univ) x=Az x; have h:=sumK_bits hr Finset.univ x
    simpa only [Z57,Az,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,show ones Finset.univ x=wt x.val from (norm_eq_sum _).symm] using h
  have n:transform N=Bn (C:=C):=by funext x; have h:=aux_mass hk ev hf hi ell hr empty x; unfold Bn; omega
  fin_cases i
  · exact congrFun z u
  · exact congrFun n u
  · change transform Az u=256*Z57 u; rw [←z,transform_twice hk hr]
  · change transform Bn u=256*N u; rw [←n,transform_twice hk hr]

theorem invol (x c:C):x+c+c=x:=by ext i; exact (by decide : ∀ a b:F,a+b+b=a) _ _
theorem pair_sign (ev:∀ x:C,2∣wt x.val) (c x:C) (qc:chi c= -1) :
    K x c= -(chi x*chi (x+c)) := by
  rw [chi_product ev,qc]
  have sq:(chi x)^2=1:=(by decide : ∀ t:F,(sign t)^2=1) _
  linear_combination -(K x c)*sq

def residualPair (a b d e a' b' d' e' χ:ℤ):ℤ:=256*(a*b'+b*a')-χ*(d*e+d'*e')
theorem residual_zero (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) (i j:Fin 4)
    (c:C) (qc:chi c= -1) :
    ∑ x:C,residualPair (source4 i x) (source4 j x) (target4 i x) (target4 j x)
      (source4 i (x+c)) (source4 j (x+c)) (target4 i (x+c)) (target4 j (x+c)) (-(chi x*chi (x+c)))=0 := by
  let g (x:C):=target4 i x*target4 j x*K x c
  have u:=shifted_correlation hk hr (source4 i) (source4 j) c
  have v:=shifted_correlation hk hr (source4 j) (source4 i) c
  simp_rw [transform4 hk ev hf hi ell hr empty] at u v
  have alt:(∑ x:C,target4 j x*target4 i x*K x c)=∑ x:C,g x:=by apply Finset.sum_congr rfl; intro x _; dsimp [g]; ring
  rw [alt] at v; change _=∑ x:C,g x at u
  have shift:(∑ x:C,g (x+c))=∑ x:C,g x:=Equiv.sum_comp (Equiv.addRight c) g
  have row (x:C):residualPair (source4 i x) (source4 j x) (target4 i x) (target4 j x)
      (source4 i (x+c)) (source4 j (x+c)) (target4 i (x+c)) (target4 j (x+c)) (-(chi x*chi (x+c)))=
      256*(source4 i x*source4 j (x+c))+256*(source4 j x*source4 i (x+c))-g x-g (x+c):=by
    dsimp [residualPair,g]; rw [pair_sign ev c x qc,pair_sign ev c (x+c) qc,invol]; ring
  simp only [row,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,u,v,shift]; ring

theorem aux_triangle (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hk:rank C=8)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (c x:C) :
    auxWeight c≤auxWeight x+auxWeight (x+c) ∧ auxWeight x+auxWeight (x+c)+auxWeight c≤56 ∧
    auxWeight x≤auxWeight (x+c)+auxWeight c ∧ auxWeight (x+c)≤auxWeight x+auxWeight c := by
  let a:=fun t:C=>obs t x; let b:=fun t:C=>obs t (x+c); let h:=fun t:C=>obs t c
  have point (t:C):h t≤a t+b t ∧ a t+b t+h t≤2 ∧ a t≤b t+h t ∧ b t≤a t+h t:=by
    dsimp [a,b,h,obs]; simp only [dot_add_right]
    exact (by decide : ∀ a h:F,(h.val:ℤ)≤a.val+(a+h).val ∧ (a.val:ℤ)+(a+h).val+h.val≤2 ∧
      (a.val:ℤ)≤(a+h).val+h.val ∧ ((a+h).val:ℤ)≤a.val+h.val) _ _
  have pos (t:C):0≤N t:=by simpa [L,colMass,empty] using L_nonneg hd ev t
  have sum {f g:C→ℤ} (p:∀ t,f t≤g t) : (∑ t:C,N t*f t)≤∑ t:C,N t*g t:=
    Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (p t) (pos t))
  have p:=sum (fun t=>(point t).1); have q:=sum (fun t=>(point t).2.1)
  have r:=sum (fun t=>(point t).2.2.1); have s:=sum (fun t=>(point t).2.2.2)
  simp only [a,b,h,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,obs_weight,N_total hk ev hf hi ell hr,empty,Finset.card_empty] at p q r s
  exact ⟨p,by omega,r,s⟩
end Binary57.Marks
