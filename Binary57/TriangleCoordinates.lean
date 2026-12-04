import Binary57.TriangleSpace
import Binary57.KernelSplit
namespace Binary57.Triangle
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {C:BinaryCode 57} (A:Triangle C)
abbrev basis3 (i:Fin 3) := unit 3 i

structure ChartData (A:Triangle C) where
  T : Word 3 →ₗ[F] C
  Y : Word 2 →ₗ[F] C
  dual : ∀ b,A.bits (T b)=b
  neutral : ∀ y,A.bits (Y y)=0
  perp : ∀ y b,dot (Y y).val (T b).val=0
  outside : ∀ y,y≠0 → Y y∉A.U.range
  orth01 : dot (T (basis3 0)).val (T (basis3 1)).val=0

private theorem finish_chart (hk:rank C=8) (T:Word 3 →ₗ[F] C)
    (lt:∀ b,Isotropic.eval (polarMap C) A.U (T b)=b)
    (orth:dot (T (basis3 0)).val (T (basis3 1)).val=0) : Nonempty (ChartData A) := by
  let B := polarMap C
  let L := Isotropic.eval B A.U
  have sym (x y:C) : B x y=B y x := dot_comm _ _
  let K : Submodule F C := (coordinate B A.U T).ker
  letI : Module.Free F K := Module.Free.of_divisionRing F K
  let split := Isotropic.split B A.U T sym A.iso lt
  have dims := split.finrank_eq
  change Module.finrank F ((Word 3×Word 3)×K)=Module.finrank F C at dims
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_fin_fun,show Module.finrank F C=8 from hk] at dims
  obtain ⟨Y⟩ : Nonempty (Word 2 ≃ₗ[F] K) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  let j := K.subtype.comp Y.toLinearMap
  have ker (y:Word 2) : coordinate B A.U T (j y)=0 := (Y y).property
  have both (y:Word 2) := neutral_kernel B A.U T (j y) (ker y)
  have nullU (y:Word 2) : L (j y)=0 := (both y).1
  have nullT (y:Word 2) : Isotropic.eval B T (j y)=0 := (both y).2
  refine ⟨⟨T,j,fun b => (A.form_eval _).symm.trans (lt b),fun y => (A.form_eval _).symm.trans (nullU y),?_,?_,orth⟩⟩
  · intro y b; change B (T b) (j y)=0
    rw [sym,eval_total B T sym,nullT]; simp [dot]
  · intro y ne mem
    have z := kernel_disjoint B A.U T sym A.iso lt (j y) (ker y) mem
    exact ne (Y.injective (Subtype.ext (show (Y y).val=(Y 0).val by rw [map_zero]; exact z)))

theorem chartData (hk : rank C=8) (hi : Function.Injective (column C))
    (ev : ∀ x:C,2∣wt x.val) (hr : Module.finrank F (radical C)=0) : Nonempty (ChartData A) := by
  let B := polarMap C
  have sym (x y:C) : B x y=B y x := dot_comm _ _
  have inj : Function.Injective B := LinearMap.ker_eq_bot.mp ((polar_ker C).trans (Submodule.finrank_eq_zero.mp hr))
  let L := Isotropic.eval B A.U
  have onto : Function.Surjective L := eval_onto B A.U sym inj (A.U_inj hi ev)
  obtain ⟨T0,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have e0 (b:Word 3) : L (T0 b)=b := DFunLike.congr_fun right b
  let d := dot (T0 (basis3 0)).val (T0 (basis3 1)).val
  let T := T0 + ((LinearMap.proj (1:Fin 3) : Word 3 →ₗ[F] F).smulRight (d • A.c 0))
  have lt (b:Word 3) : L (T b)=b := by
    change L (T0 b+b 1 • d • A.c 0)=_
    have nul : L (A.c 0)=0 := by rw [←A.U_unit 0]; exact (A.form_eval _).trans (A.U_bits _)
    rw [map_add,map_smul,map_smul,nul,smul_zero,smul_zero,add_zero,e0]
  have orth : dot (T (basis3 0)).val (T (basis3 1)).val=0 := by
    have a : T (basis3 0)=T0 (basis3 0) := by change T0 _+(basis3 0) 1 • _=_; rw [show (basis3 0) 1=0 by decide,zero_smul,add_zero]
    have b : T (basis3 1)=T0 (basis3 1)+d • A.c 0 := by change T0 _+(basis3 1) 1 • _=_; rw [show (basis3 1) 1=1 by decide,one_smul]
    have z := congrFun (e0 (basis3 0)) (0:Fin 3)
    change dot (T0 (basis3 0)).val (A.U (basis3 0)).val=1 at z
    rw [A.U_unit] at z
    rw [a,b,Submodule.coe_add,dot_add_right]
    rw [dot_comm (T0 (basis3 0)).val (d • A.c 0).val]
    change d+(Binary60.dotLin (T0 (basis3 0)).val) (d • (A.c 0).val)=0
    rw [map_smul]; change d+d*dot (A.c 0).val (T0 (basis3 0)).val=0
    rw [dot_comm (A.c 0).val,z,mul_one]; exact (by decide : ∀ x:F,x+x=0) _
  exact A.finish_chart hk T lt orth

end Binary57.Triangle
