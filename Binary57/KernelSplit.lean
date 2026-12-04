import Binary57.IsotropicSplit
namespace Binary57.Isotropic
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical
set_option maxRecDepth 8192
variable {V:Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {k:ℕ}
theorem neutral_kernel (B:DualPair V) (U T:Word k →ₗ[F] V) (y:V) (m:y∈(coordinate B U T).ker) :
    eval B U y=0 ∧ eval B T y=0 := by
  change (eval B T y-eval B T (T (eval B U y)),eval B U y)=(0,0) at m
  have l : eval B U y=0 := congrArg Prod.snd m
  have r := congrArg Prod.fst m
  change eval B T y-eval B T (T (eval B U y))=0 at r
  exact ⟨l,by simpa only [l,map_zero,sub_zero] using r⟩

theorem kernel_disjoint (B:DualPair V) (U T:Word k →ₗ[F] V) (sym:∀ x y,B x y=B y x)
    (iso:∀ a b,B (U a) (U b)=0) (dual:∀ b,eval B U (T b)=b)
    (y:V) (m:y∈(coordinate B U T).ker) (sub:y∈U.range) : y=0 := by
  obtain ⟨u,rfl⟩ := sub
  have h:=coordinate_lift B U T sym iso dual u 0
  change coordinate B U T (U u+T 0)=(u,0) at h
  change coordinate B U T (U u)=0 at m
  rw [map_zero,add_zero,m] at h
  have e:u=0 := (congrArg Prod.fst h).symm
  rw [e,map_zero]
end Binary57.Isotropic
