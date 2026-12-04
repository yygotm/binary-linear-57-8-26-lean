import Binary57.AuxiliaryTwentyFour
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxHeartbeats 1800000

variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem aux24_signed_restriction (hr:Module.finrank F (radical C)=2)
    (g:Word 6→F) (L:Submodule F (Word 6)) (Q:L→F)
    (inside:∀ u:L,D.FT (fun x=>sign (g x)) u.val=16*sign (Q u))
    (outside:∀ u∉L,D.FT (fun x=>sign (g x)) u=0) (p:Word 6) :
    (∑ u:L,sign (Q u)*D.pk p u.val)=4*sign (g p) := by
  let a:=D.FT (fun y=>sign (g y))
  have inv:=D.plane_twice hr (fun y=>sign (g y)) p
  change (∑ y,a y*D.pk p y)=64*sign (g p) at inv
  let S:Finset (Word 6):=Finset.univ.filter (fun y=>y∈L)
  have sum:(∑ x:L,a x.val*D.pk p x.val)=∑ y:Word 6,a y*D.pk p y:=by
    rw [←Finset.sum_subtype S (fun y=>by simp [S]) (fun y=>a y*D.pk p y)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ q
    have ny:y∉L:=fun hy=>q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
    rw [show a y=0 from outside y ny,zero_mul]
  rw [←sum] at inv
  simp only [show ∀ y:L,a y.val=16*sign (Q y) from inside,mul_assoc,←Finset.mul_sum] at inv
  omega

 

theorem aux24_positive_incidence (D:Chart C 6 2) (L:Submodule F (Word 6)) (Q:L→F)
    (dim:Module.finrank F L=4) (gauss:(∑ x:L,sign (Q x))=4)
    (g:Word 6→F) (p:Word 6) (signed:(∑ x:L,sign (Q x)*D.pk p x.val)=4*sign (g p)) :
    let fixes:=∀ x:L,D.quotientPair p x.val=0
    let n:ℤ:=∑ x:L,if Q x=1 then ((D.quotientPair p x.val).val:ℤ) else 0
    (fixes→g p=0 ∧ n=0) ∧ (¬fixes→n=3+sign (g p)) := by
  classical
  dsimp only
  have b:(Fintype.card L:ℤ)=16:=by rw [Module.card_eq_pow_finrank (K:=F),dim]; decide
  have count:(∑ x:L,if Q x=1 then (1:ℤ) else 0)=6:=by
    have e (q:F):sign q=1-2*(if q=1 then 1 else 0):=(by decide : ∀ q:F,sign q=1-2*(if q=1 then 1 else 0)) q
    simp only [e,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,b,←Finset.mul_sum] at gauss
    omega
  by_cases f:∀ x:L,D.quotientPair p x.val=0
  · have ch (x:L):D.pk p x.val=1:=by rw [pk,f]; decide
    have cp:=signed
    simp only [ch,mul_one,gauss] at cp
    have gp:g p=0:=(Binary60.Low.bitCases _).resolve_right (by intro h; rw [h,show sign (1:F)= -1 by decide] at cp; omega)
    refine ⟨fun _=>⟨gp,?_⟩,fun e=>(e f).elim⟩
    simp only [f,ZMod.val_zero,Nat.cast_zero,ite_self,Finset.sum_const_zero]
  · refine ⟨fun e=>(f e).elim,fun _=>?_⟩
    push Not at f
    obtain ⟨y,yy⟩:=f
    have pp:D.pk p y.val= -1:=by
      rw [pk,(Binary60.Low.bitCases _).resolve_left yy]
      decide
    have split (x:L):D.pk p (x+y).val=D.pk p x.val*D.pk p y.val:=by
      rw [pk,Submodule.coe_add,map_add,sign_add]
      rfl
    have z:=Equiv.sum_comp (Equiv.addRight y) (fun x:L=>D.pk p x.val)
    change (∑ x:L,D.pk p (x+y).val)=_ at z
    simp only [split,pp,←Finset.sum_mul] at z
    have z0:(∑ x:L,D.pk p x.val)=0:=by omega
    have row (x:L):
        4*(if Q x=1 then ((D.quotientPair p x.val).val:ℤ) else 0)=
        2*(if Q x=1 then 1 else 0)-D.pk p x.val+sign (Q x)*D.pk p x.val := by
      unfold pk
      exact (by decide : ∀ q k:F,4*(if q=1 then (k.val:ℤ) else 0)=
        2*(if q=1 then 1 else 0)-sign k+sign q*sign k) _ _
    have u:=Finset.sum_congr (s₁:=(Finset.univ:Finset L)) rfl (fun x _=>row x)
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,count,z0,signed] at u
    omega

end Binary57.Chart
