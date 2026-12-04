import Binary57.AuxRankFourWalsh
import Binary57.QuadraticEquiv
import Binary57.NineOneAffineOmega
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

def twoAnis (x:Word 4):F:=x 0+x 1+x 0*x 1+x 2+x 3+x 2*x 3

theorem twoAnis_add (x y:Word 4):twoAnis (x+y)=twoAnis x+twoAnis y+stdPair 2 0 x y := by
  change twoAnis (x+y)=twoAnis x+twoAnis y+
    (x 0*y 1+x 1*y 0+(x 2*y 3+x 3*y 2+0))
  simp only [twoAnis,Pi.add_apply]
  ring

theorem quadric_four_chart {V:Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (dim:Module.finrank F V=4) (Q:V→F) (q0:Q 0=0) (dq:degreeLE 2 Q)
    (gauss:(∑ x:V,sign (Q x))=4) :
    ∃ E:Word 4≃ₗ[F] V,∀ x,Q (E x)=twoAnis x := by
  let F0: Word 4≃ₗ[F] V:=LinearEquiv.ofFinrankEq _ _ ((Module.finrank_fin_fun F).trans dim.symm)
  let g (x:Word 4):F:=Q (F0 x)
  have gd:degreeLE 2 g:=degree_precomp 2 F0.toLinearMap.toAddMonoidHom Q dq
  let A:=polarMap gd
  have g0:g 0=0:=by unfold g; rw [map_zero,q0]
  have G:(∑ x:Word 4,sign (g x))=4:=(Equiv.sum_comp F0.toEquiv (fun x=>sign (Q x))).trans gauss
  have a:=hasPolar_of_degree gd
  change HasPolar g A at a
  have rk:Module.finrank F A.range=4:=by
    have u:=Submodule.finrank_le A.range
    rw [Module.finrank_fin_fun] at u
    have ga:=gauss_squared a
    rw [G] at ga
    have e : (2:ℤ)^(8-Module.finrank F A.range)=16:=(ga.resolve_left (by decide)).symm
    have test:∀ r:Fin 5,(2:ℤ)^(8-(r:Fin 5).val)=16→(r:Fin 5).val=4:=by decide
    exact test ⟨Module.finrank F A.range,by omega⟩ e
  have ai:Function.Injective A:=by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h:=A.finrank_range_add_finrank_ker
    rw [rk,Module.finrank_fin_fun] at h
    omega
  have polar (x y:Word 4):g (x+y)=g x+g y+dot x (A y):=by
    have h:=a x y
    simpa only [g0,add_zero,add_assoc] using h
  have alt (x:Word 4):dot x (A x)=0:=by
    have t:=polar x x
    rwa [(add_eq_zero_iff_eq _ _).mpr rfl,g0,CharTwo.add_self_eq_zero,zero_add,eq_comm] at t
  have symm (x y:Word 4):dot x (A y)=dot y (A x):=by
    have yx:=polar y x
    rw [add_comm y x,add_comm (g y) (g x),polar x y] at yx
    exact add_left_cancel yx
  let B:DualPair (Word 4):=
    { toFun:=fun x=>Binary60.dotLin (A x)
      map_add':=fun x y=>LinearMap.ext (fun z=>by
        change dot z (A (x+y))=dot z (A x)+dot z (A y)
        rw [map_add,dot_add_right])
      map_smul':=fun t x=>LinearMap.ext (fun z=>by
        change dot z (A (t • x))=t*dot z (A x)
        rw [map_smul]
        simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _=>by ring)) }
  have bb (x y:Word 4):B x y=dot y (A x):=rfl
  have bi:Function.Injective B:=by
    intro x y e
    apply ai
    funext j
    have h:=DFunLike.congr_fun e (Isotropic.unit 4 j)
    rw [bb,bb] at h
    simpa only [dot,Isotropic.unit,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h
  obtain ⟨E,law⟩:=standard_exists 2 _ B alt (fun x y=>symm y x) bi (by rw [Module.finrank_fin_fun])
  let P (x:Word 4):F:=g (E x)
  have e0:P 0=0:=by unfold P; rw [map_zero,g0]
  have ep (x y:Word 4):P (x+y)=P x+P y+stdPair 2 0 x y := by
    unfold P
    rw [map_add,polar]
    congr 1
    exact (symm _ _).trans (law x y)
  have sumb:(∑ x:Word 4,sign (P x))=4:=(Equiv.sum_comp E.toEquiv (fun x=>sign (g x))).trans G
  have sumh:(∑ x:Word 4,sign (twoAnis x))=4:=by decide +kernel
  have lin1 (x y z:Word 4):stdPair 2 0 x (y+z)=stdPair 2 0 x y+stdPair 2 0 x z :=
    (by decide +kernel : ∀ x y z:Word 4,stdPair 2 0 x (y+z)=stdPair 2 0 x y+stdPair 2 0 x z) x y z
  have lin2 (x:Word 4) (t:F) (y:Word 4):stdPair 2 0 x (t • y)=t • stdPair 2 0 x y :=
    (by decide +kernel : ∀ (x:Word 4) (t:F) (y:Word 4),stdPair 2 0 x (t • y)=t • stdPair 2 0 x y) x t y
  let cp (x:Word 4):Module.Dual F (Word 4):=
    { toFun:=stdPair 2 0 x
      map_add':=lin1 x
      map_smul':=lin2 x }
  let C:DualPair (Word 4):=
    { toFun:=cp
      map_add':=fun x y=>LinearMap.ext (fun z=>
        (by decide +kernel : ∀ x y z:Word 4,stdPair 2 0 (x+y) z=stdPair 2 0 x z+stdPair 2 0 y z) x y z)
      map_smul':=fun t x=>LinearMap.ext (fun y=>
        (by decide +kernel : ∀ (t:F) (x y:Word 4),stdPair 2 0 (t • x) y=t • stdPair 2 0 x y) t x y) }
  have altC:∀ x,C x x=0:=(by decide +kernel : ∀ x:Word 4,stdPair 2 0 x x=0)
  have symC:∀ x y,C x y=C y x:=(by decide +kernel : ∀ x y:Word 4,stdPair 2 0 x y=stdPair 2 0 y x)
  have injC:Function.Injective C:=by
    intro x y h
    apply (by decide +kernel : ∀ x y:Word 4,(∀ z,stdPair 2 0 x z=stdPair 2 0 y z)→x=y) x y
    exact DFunLike.congr_fun h
  obtain ⟨U,b⟩:=refinement_equiv C altC symC injC P twoAnis e0 (by decide)
    ep twoAnis_add (sumh.trans sumb.symm) (by rw [sumb]; decide)
  exact ⟨(U.trans E).trans F0,b⟩

end Binary57
