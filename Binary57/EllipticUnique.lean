import Binary57.EllipticGram
import Binary57.MassTwo
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C:BinaryCode 57}
theorem unique_double (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (c d:C) (hc:N c=2) (hdbl:N d=2) : c=d := by
  by_contra ne
  have same (x:C):L x=N x:=by simp [L,colMass,empty]
  have pos (x:C):0≤N x:=same x ▸ L_nonneg hd ev x
  have q (x:C) (h:0<N x):halfBit x.val=1:=by by_contra e; simp [N,e] at h
  have qc:=q c (by omega)
  have cd:dot d.val c.val=0:=(small_doubles hk hd ev hf hi ell hr empty).2 d c hdbl hc
  let H (x:C) : ℤ:=if dot x.val c.val=0 then N x else 0
  have mass:(∑ x:C,H x)=6:=by
    have h:=perp_formula hk ev hf hi ell hr c qc
    simp only [perpMass,same,empty,Finset.card_empty,Nat.cast_zero,mul_zero,add_zero,hc] at h
    exact h
  let R (x:C):=H x-2*atom c x-2*atom d x
  have rn (x:C):0≤R x:=by
    by_cases a:x=c
    · subst x; simp [R,H,atom,ne,Symplectic.alternating ev,hc]
    by_cases b:x=d
    · subst x; simp [R,H,atom,a,cd,hdbl]
    · simp only [R,atom,if_neg a,if_neg b,mul_zero,sub_zero,H]; split <;> first | exact pos _ | rfl
  have rs:(∑ x,R x)=2:=by simp only [R,Finset.sum_sub_distrib,←Finset.mul_sum,atom_sum,mass]; decide
  obtain ⟨a,b,eq⟩:=mass_two R rn rs
  have nzA:0<R a:=by rw [eq]; by_cases e:a=b <;> simp [atom,e]
  have nzB:0<R b:=by rw [eq]; by_cases e:b=a <;> simp [atom,e]
  have vals (x:C) (h:0<R x):0<N x ∧ dot x.val c.val=0:=by
    have ac:0≤atom c x:=by simp [atom]; split <;> decide
    have ad:0≤atom d x:=by simp [atom]; split <;> decide
    dsimp only [R,H] at h; split_ifs at h with yes
    · exact ⟨by omega,yes⟩
    · omega
  obtain ⟨pa,oa⟩:=vals a nzA; obtain ⟨pb,_⟩:=vals b nzB
  have obsEq (v:C):dot a.val v.val+dot b.val v.val=dot c.val v.val:=by
    have sumEq (x:C):H x*obs x v=atom a x*obs x v+atom b x*obs x v+
        2*(atom c x*obs x v)+2*(atom d x*obs x v):=by
      have t:=eq x; dsimp [R] at t; linear_combination obs x v*t
    have t:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>sumEq x)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,atom_obs] at t
    have s:=slice_vector hk ev hf hi ell hr empty c v
    change ((∑ x:C,H x*obs x v :ℤ):F)=_ at s; rw [t] at s
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,show (2:F)=0 by decide,zero_mul,add_zero,
      obs,Int.cast_natCast,ZMod.natCast_zmod_val] using s
  have inside:a+b+c∈radical C:=by
    intro v; change dot v.val (a+b+c).val=0
    rw [dot_comm]; simp only [Submodule.coe_add,dot_add_left,obsEq]
    exact (by decide : ∀ t:F,t+t=0) _
  have e:a+b+c=0:=by simpa only [Submodule.finrank_eq_zero.mp hr,Submodule.mem_bot] using inside
  have bc:c+a=b:=by
    ext i
    have t:=congrArg (fun x:C=>x.val i) e
    change a.val i+b.val i+c.val i=0 at t
    exact (by decide : ∀ x y z:F,x+y+z=0 → z+x=y) _ _ _ t
  have qca:=halfBit_add ev c a
  rw [bc,q a pa,q b pb,qc,dot_comm,oa] at qca
  exact (by decide : ¬((1:F)=1+1+0)) qca
end Binary57.Marks
