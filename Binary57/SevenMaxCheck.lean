import Binary57.SevenCheck
import Binary57.QuadraticBasisExt
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def evenSeven : Word 6→ₗ[F] Word 7 where
  toFun x := Fin.snoc x (∑ i,x i)
  map_add' x y := by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.snoc_last,Pi.add_apply,Finset.sum_add_distrib]
    · simp [Pi.add_apply]
  map_smul' b x := by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.snoc_last,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    · simp [Pi.smul_apply]

theorem evenSeven_inj : Function.Injective evenSeven := by
  intro x y h; funext i
  simpa only [evenSeven,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_castSucc] using congrFun h i.castSucc

theorem evenSeven_range : evenSeven.range=(Binary60.dotLin (fun _=>1 : Word 7)).ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    change dot (evenSeven x) (fun _=>1)=0
    rw [dot,Fin.sum_univ_castSucc]
    simp only [evenSeven,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_castSucc,Fin.snoc_last,mul_one]
    exact (by decide : ∀ t:F,t+t=0) _
  · rw [LinearMap.finrank_range_of_inj evenSeven_inj,Module.finrank_fin_fun]
    have nz : Binary60.dotLin (fun _=>1 : Word 7)≠0:=by
      intro z
      have k := DFunLike.congr_fun z (Isotropic.unit 7 0)
      exact (by decide : dot (Isotropic.unit 7 0) (fun _=>1)≠0) k
    have d:=Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rw [Module.finrank_fin_fun] at d; omega

def paritySeven (x:Word 6):F:=((wt (evenSeven x)/2:ℕ):F)
def evenPolar : DualPair (Word 6) := {
  toFun x := (Binary60.dotLin (evenSeven x)).comp evenSeven
  map_add' x y := by
    apply LinearMap.ext; intro z
    change dot (evenSeven z) (evenSeven (x+y))=dot (evenSeven z) (evenSeven x)+dot (evenSeven z) (evenSeven y)
    rw [map_add,dot_add_right]
  map_smul' b x := by
    rcases Binary60.Low.bitCases b with rfl|rfl
    · apply LinearMap.ext
      intro y; simp only [zero_smul,map_zero,LinearMap.comp_apply,LinearMap.zero_apply]
      change dot (evenSeven y) 0=0; simp [dot]
    · simp }

theorem paritySeven_add (x y:Word 6) :
    paritySeven (x+y)=paritySeven x+paritySeven y+evenPolar x y := by
  let E := evenSeven.range
  let T : Word 6→ₗ[F] E := evenSeven.rangeRestrict
  have ev : ∀ x:E,2∣wt x.val := by
    intro z
    have t:z.val∈evenSeven.range:=z.property
    rw [evenSeven_range,LinearMap.mem_ker] at t
    have h:= (ZMod.natCast_eq_zero_iff (wt z.val) 2).mp
    apply h
    change dot z.val (fun _=>1)=0 at t
    simpa only [dot,mul_one,wt,norm_eq_sum,Nat.cast_sum,ZMod.natCast_zmod_val] using t
  have eq:=halfBit_add ev (T x) (T y)
  rw [←map_add] at eq
  exact eq.trans (congrArg (fun b:F=>paritySeven x+paritySeven y+b) (dot_comm _ _))

 
theorem seven_check_not_all (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (m:D.nConst=7) (eq:(D.siteEval m).range=(Binary60.dotLin (fun _=>1 : Word 7)).ker) : False := by
  let f:=D.siteEval m
  have inj:=D.site_injective m (by decide) hk hd ev (by omega)
  have range : evenSeven.range=f.range:=evenSeven_range.trans eq.symm
  let J:Word 6≃ₗ[F] Word 6:=(LinearEquiv.ofInjective evenSeven evenSeven_inj).trans
    ((LinearEquiv.ofEq _ _ range).trans (LinearEquiv.ofInjective f inj).symm)
  have comm (x:Word 6):D.siteEval m (J x)=evenSeven x:=by
    change f (J x)=_
    have e:((LinearEquiv.ofInjective f inj) (J x)).val=evenSeven x:=by
      dsimp [J]; simp
    exact e
  let B:DualPair (Word 6):=J.toLinearMap.dualMap.comp (D.quotientPair.comp J.toLinearMap)
  have qadd (x y:Word 6):D.qBase (J (x+y))=D.qBase (J x)+D.qBase (J y)+B x y := by
    rw [map_add,D.base_add ev]
    exact congrArg (fun b:F=>D.qBase (J x)+D.qBase (J y)+b) (dot_comm _ _)
  have low (x:Word 6) (nx:x≠0) (w:wt (evenSeven x)=2) : D.qBase (J x)=paritySeven x := by
    have z:=D.seven_low_words m hk hd ev (by omega) (J x)
      (fun e=>nx (J.map_eq_zero_iff.mp e)) (by rw [comm,w])
    rw [z,paritySeven,w]; decide
  have q0:D.qBase (J 0)=0 := by rw [map_zero]; simp [qBase,halfBit]
  have r0:paritySeven 0=0:=by decide
  have axis (i:Fin 6) : D.qBase (J (Isotropic.unit 6 i))=paritySeven (Isotropic.unit 6 i) :=
    low _ ((by decide : ∀ j:Fin 6,Isotropic.unit 6 j≠0) i)
      ((by decide : ∀ j:Fin 6,wt (evenSeven (Isotropic.unit 6 j))=2) i)
  have pair (i j:Fin 6): D.qBase (J (Isotropic.unit 6 i+Isotropic.unit 6 j))=paritySeven (Isotropic.unit 6 i+Isotropic.unit 6 j) := by
    by_cases t:i=j
    · subst j; rw [((by decide : ∀ j:Fin 6,Isotropic.unit 6 j+Isotropic.unit 6 j=0) i),q0,r0]
    · apply low
      · exact (by decide : ∀ a b:Fin 6,a≠b→Isotropic.unit 6 a+Isotropic.unit 6 b≠0) i j t
      · exact (by decide : ∀ a b:Fin 6,a≠b→wt (evenSeven (Isotropic.unit 6 a+Isotropic.unit 6 b))=2) i j t
  have same:=quadratic_basis_ext (fun x=>D.qBase (J x)) paritySeven B evenPolar qadd paritySeven_add q0 r0 axis pair
  have h:=D.sign_plane hk ev (by omega)
  rw [←J.toEquiv.sum_comp (fun x=>sign (D.qBase x))] at h
  change 4*(∑ x:Word 6,sign (D.qBase (J x)))=_ at h
  rw [show (fun x:Word 6=>sign (D.qBase (J x)))=fun x=>sign (paritySeven x) from congrArg (fun r=>sign ∘ r) same,
    show (∑ x:Word 6,sign (paritySeven x))=8 by decide +kernel,br] at h
  omega
end Binary57.Chart
