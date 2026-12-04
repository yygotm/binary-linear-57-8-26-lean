import Binary57.PairNormalBase
namespace Binary57.PairNormal
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def q4Model (x:V):F :=
  x 0+x 1+x 2+x 3+x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3+x 4*x 5
def evalMap (a:Fin 6→V) : V→ₗ[F] V := ∑ i,(LinearMap.proj i).smulRight (a i)
def swapModel : V→ₗ[F] V := evalMap ![pt 16,pt 32,pt 49,pt 50,pt 4,pt 8]
def unswapModel : V→ₗ[F] V := evalMap ![pt 7,pt 11,pt 16,pt 32,pt 1,pt 2]

def modelMap : V≃ₗ[F] V :=
  { swapModel with
    invFun := unswapModel
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

theorem q4_map : ∀ x:V,Q (modelMap x)=q4Model x := by decide +kernel
theorem q4_model_pins : modelMap (pt 1)=pt 16 ∧ modelMap (pt 14)=pt 35 ∧ modelMap (pt 7)=pt 1 := by decide +kernel

def swapFifteen : V→ₗ[F] V := evalMap ![pt 16,pt 32,pt 52,pt 56,pt 1,pt 2]
def unswapFifteen : V→ₗ[F] V := evalMap ![pt 16,pt 32,pt 7,pt 11,pt 1,pt 2]
def modelFifteen : V≃ₗ[F] V :=
  { swapFifteen with
    invFun := unswapFifteen
    left_inv := by decide +kernel
    right_inv := by decide +kernel }
theorem q15_map : ∀ x:V,Q (modelFifteen x)=q4Model x := by decide +kernel
theorem q15_model_pins : modelFifteen (pt 16)=pt 1 ∧ modelFifteen (pt 32)=pt 2 := by decide +kernel
end Binary57.PairNormal
