import Binary57.SymplecticCode
import Binary57.SelectedWalsh
namespace Binary57.Isotropic
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def unit (k:Nat) (i : Fin k) : Word k := Pi.single i 1
def eval {k} (B:DualPair V) (U:Word k →ₗ[F] V) : V →ₗ[F] Word k :=
  LinearMap.pi (fun i => B (U (unit k i)))

theorem decompose {k} (u:Word k) : (∑ i,u i • unit k i)=u := by
  funext j; simp [unit,Finset.sum_apply,Pi.single_apply,smul_ite]

theorem eval_total {k} (B:DualPair V) (U:Word k →ₗ[F] V)
    (sym:∀ x y,B x y=B y x) (x:V) (u:Word k) :
    B x (U u)=dot (eval B U x) u := by
  conv_lhs => rw [←decompose u]
  simp only [map_sum,map_smul,smul_eq_mul,dot]
  apply Finset.sum_congr rfl; intro i _
  rw [sym x]; exact mul_comm _ _

theorem eval_onto {k} (B:DualPair V) (U:Word k →ₗ[F] V)
    (sym:∀ x y,B x y=B y x) (nond:Function.Injective B) (inj:Function.Injective U) :
    Function.Surjective (eval B U) := by
  have onto : Function.Surjective B := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj nond,Subspace.dual_finrank_eq]))
  obtain ⟨P,inv⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  intro u; obtain ⟨x,h⟩ := onto ((Binary60.dotLin u).comp P)
  refine ⟨x,?_⟩; funext i; change B (U (unit k i)) x=u i
  rw [sym,h]; change dot (P (U (unit k i))) u=u i
  have e := DFunLike.congr_fun inv (unit k i)
  change P (U (unit k i))=unit k i at e; rw [e]
  simp [unit,dot,Pi.single_apply,ite_mul]

 

def coordinate {k} (B:DualPair V) (U T:Word k →ₗ[F] V) : V →ₗ[F] (Word k×Word k) :=
  (eval B T-(eval B T).comp (T.comp (eval B U))).prod (eval B U)
def lift {k} (U T:Word k →ₗ[F] V) : (Word k×Word k) →ₗ[F] V := U.coprod T

theorem coordinate_lift {k} (B:DualPair V) (U T:Word k →ₗ[F] V)
    (sym:∀ x y,B x y=B y x) (iso:∀ a b,B (U a) (U b)=0)
    (dual:∀ v,eval B U (T v)=v) (u v:Word k) :
    coordinate B U T (lift U T (u,v))=(u,v) := by
  have left : eval B U (U u)=0 := by funext i; exact iso _ _
  have right : eval B T (U u)=u := by
    funext i; change B (T (unit k i)) (U u)=_
    rw [eval_total B U sym,dual]; simp [dot,unit,Pi.single_apply,ite_mul]
  change (eval B T (U u+T v)-eval B T (T (eval B U (U u+T v))),eval B U (U u+T v))=_
  simp only [map_add,left,dual,zero_add,right,add_sub_cancel_right]

noncomputable def split {k} (B:DualPair V) (U T:Word k →ₗ[F] V)
    (sym:∀ x y,B x y=B y x) (iso:∀ a b,B (U a) (U b)=0) (dual:∀ v,eval B U (T v)=v) :
    ((Word k×Word k)×(coordinate B U T).ker) ≃ₗ[F] V where
  toFun a := lift U T a.1+a.2.val
  invFun x := (coordinate B U T x,⟨x-lift U T (coordinate B U T x),by
    rw [LinearMap.mem_ker,map_sub,coordinate_lift B U T sym iso dual,sub_self]⟩)
  left_inv a := by
    rcases a with ⟨⟨u,v⟩,y⟩; have z : coordinate B U T y.val=0 := y.property
    apply Prod.ext
    · simp only [map_add,coordinate_lift B U T sym iso dual,z,add_zero]
    · apply Subtype.ext; simp only [map_add,coordinate_lift B U T sym iso dual,z,add_zero]; abel
  right_inv x := by dsimp only; abel
  map_add' x y := by simp [map_add]; abel
  map_smul' x y := by simp [map_smul,smul_add]

end Binary57.Isotropic
