import Binary57.Aux24EvenChart
import Binary57.AuxRankFourWalsh
namespace Binary57.EightEven
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

def flatXY : XY≃ₗ[F] Word 4 where
  toFun p:=![p.1 0,p.1 1,p.2 0,p.2 1]
  invFun x:=(![x 0,x 1],![x 2,x 3])
  left_inv p:=by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
  right_inv x:=by funext i; fin_cases i <;> rfl
  map_add' p q:=by funext i; fin_cases i <;> rfl
  map_smul' c p:=by funext i; fin_cases i <;> rfl

def dotFirst : Word 4→ₗ[F] Plane :=
  LinearMap.pi (fun i=>LinearMap.proj (i.castLE (by decide):Fin 4))

theorem first_pair_dot : ∀ x:Plane,∀ y:Word 4,dot (flatXY (x,0)) y=dot x (dotFirst y):=by decide +kernel

theorem auxiliary_pairing (f:XY→F) (df:degreeLE 2 f) (z:f 0=0)
    (g:(∑ x:XY,sign (f x))=4∨(∑ x:XY,sign (f x))= -4)
    (μ ν:Plane→ₗ[F] F) (mu:∀ x,f (x,0)=μ x) (la:∀ y,f (0,y)=ν y):
    ∃ P:Plane≃ₗ[F] Plane,∀ x y,f (x,y)=dot x (P y)+μ x+ν y:=by
  let Q (x:Word 4):F:=f (flatXY.symm x)
  have dQ:degreeLE 2 Q:=degree_precomp 2 flatXY.symm.toLinearMap.toAddMonoidHom f df
  have zQ:Q 0=0:=by unfold Q; rw [map_zero,z]
  let A:=polarMap dQ
  have qB:(∑ x:Word 4,sign (Q x))^2=16:=by
    have eq:(∑ x:Word 4,sign (Q x))=∑ x:XY,sign (f x):=Equiv.sum_comp flatXY.symm.toEquiv (fun x:XY=>sign (f x))
    rw [eq]
    rcases g with g|g <;> rw [g] <;> decide
  have e:=gauss_squared (hasPolar_of_degree dQ)
  rw [qB] at e
  have ha:Module.finrank F A.range≤4:=by
    have t:=Submodule.finrank_le A.range
    rwa [Module.finrank_fin_fun] at t
  have ordinal:(2:ℤ)^(8-Module.finrank F A.range)=16:=(e.resolve_left (by decide)).symm
  let n:Fin 5:=⟨Module.finrank F A.range,Nat.lt_succ_of_le ha⟩
  have dim:Module.finrank F A.range=4:=
    (by decide : ∀ n:Fin 5,(2:ℤ)^(8-n.val)=16→n.val=4) n ordinal
  have ai:Function.Injective A:=by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have t:=A.finrank_range_add_finrank_ker
    rw [dim,Module.finrank_fin_fun] at t
    omega
  have pair (x y:Word 4):Q (x+y)=Q x+Q y+dot x (A y):=by
    have b:=hasPolar_of_degree dQ x y
    simpa only [zQ,add_zero] using b
  let P:=dotFirst.comp (A.comp (flatXY.toLinearMap.comp (LinearMap.inr F Plane Plane)))
  have simple (x y:Plane):f (x,y)=dot x (P y)+μ x+ν y:=by
    have e:=pair (flatXY (x,0)) (flatXY (0,y))
    rw [←map_add,show (x,(0:Plane))+((0:Plane),y)=(x,y) by simp] at e
    simp only [Q,flatXY.symm_apply_apply,mu,la,first_pair_dot] at e
    have eq:dotFirst (A (flatXY (0,y)))=P y:=rfl
    rw [eq] at e
    exact e.trans (by abel)
  have pi:Function.Injective P:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y h
    have ortho (x:Word 4):dot x (A (flatXY (0,y)))=0:=by
      obtain ⟨⟨u,v⟩,rfl⟩:=flatXY.surjective x
      have e:=pair (flatXY (u,v)) (flatXY (0,y))
      rw [←map_add,show (u,v)+((0:Plane),y)=(u,v+y) by simp] at e
      simp only [Q,flatXY.symm_apply_apply,simple,map_add,h,show ∀ z:Plane,dot z 0=0 from (by decide),zero_add,add_zero] at e
      rw [μ.map_zero,zero_add] at e
      have e':dot u (P v)+μ u+(ν v+ν y)=(dot u (P v)+μ u+ν v)+ν y+dot (flatXY (u,v)) (A (flatXY (0,y))):=e
      linear_combination -e'
    have eq:A (flatXY (0,y))=0:=by
      have t : ∀ w:Word 4,(∀ i:Fin 4,dot (unit 4 i) w=0)→w=0:=by decide +kernel
      exact t _ (fun i=>ortho (unit 4 i))
    have r:flatXY (0,y)=0:=ai (eq.trans A.map_zero.symm)
    exact congrArg Prod.snd (flatXY.map_eq_zero_iff.mp r)
  let E:=LinearEquiv.ofBijective P ⟨pi,Finite.surjective_of_injective pi⟩
  exact ⟨E,simple⟩

end Binary57.EightEven
