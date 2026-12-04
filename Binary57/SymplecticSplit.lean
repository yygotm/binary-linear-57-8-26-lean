import Binary57.SixSupport
namespace Binary57
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

namespace Symplectic
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

structure PairData (B : DualPair V) where
  a : V
  b : V
  ab : B a b=1

def PairData.proj {B : DualPair V} (p : PairData B) : V →ₗ[F] (F×F) := (B p.b).prod (B p.a)
def PairData.plane {B : DualPair V} (p : PairData B) : F×F →ₗ[F] V where
  toFun t := t.1 • p.a+t.2 • p.b
  map_add' s t := by simp [add_smul]; abel
  map_smul' r t := by simp [smul_add,smul_smul]

theorem PairData.proj_plane {B : DualPair V} (p : PairData B) (alt : ∀ v,B v v=0)
    (sym : ∀ x y,B x y=B y x) (t : F×F) : p.proj (p.plane t)=t := by
  ext <;> simp [proj,plane,alt,p.ab,sym p.b p.a]

noncomputable def PairData.split {B : DualPair V} (p : PairData B) (alt : ∀ v,B v v=0)
    (sym : ∀ x y,B x y=B y x) : ((F×F)×p.proj.ker) ≃ₗ[F] V where
  toFun t := p.plane t.1+t.2.val
  invFun x := (p.proj x,⟨x-p.plane (p.proj x),by rw [LinearMap.mem_ker,map_sub,p.proj_plane alt sym,sub_self]⟩)
  left_inv t := by
    have h : p.proj t.2.val=0 := t.2.property
    apply Prod.ext
    · simp [map_add,p.proj_plane alt sym,h]
    · apply Subtype.ext; simp [map_add,p.proj_plane alt sym,h]
  right_inv x := by dsimp only; abel
  map_add' s t := by simp [map_add]; abel
  map_smul' r t := by simp [map_smul,smul_add]

def restrictPair (B : DualPair V) (K : Submodule F V) : DualPair K where
  toFun a := (B a.val).comp K.subtype
  map_add' a b := by ext x; simp
  map_smul' t a := by ext x; simp

theorem PairData.standard {B : DualPair V} (p : PairData B) (alt : ∀ v,B v v=0)
    (sym : ∀ x y,B x y=B y x) (s t : (F×F)×p.proj.ker) :
    B (p.split alt sym s) (p.split alt sym t)=
      s.1.1*t.1.2+s.1.2*t.1.1+restrictPair B p.proj.ker s.2 t.2 := by
  have ker (u : p.proj.ker) : B p.a u.val=0 ∧ B p.b u.val=0 := by
    have eq : (B p.b u.val,B p.a u.val)=(0,0) := u.property
    exact ⟨congrArg Prod.snd eq,congrArg Prod.fst eq⟩
  change B (s.1.1 • p.a+s.1.2 • p.b+s.2.val) (t.1.1 • p.a+t.1.2 • p.b+t.2.val)=
    _+_+B s.2.val t.2.val
  simp [map_add,map_smul,alt,p.ab,sym p.b p.a,(ker s.2).1,(ker s.2).2,(ker t.2).1,(ker t.2).2,
    sym s.2.val p.a,sym s.2.val p.b]
  <;> ring

theorem PairData.nondegenerate {B : DualPair V} (p : PairData B) (alt : ∀ v,B v v=0)
    (sym : ∀ x y,B x y=B y x) (inj : Function.Injective B) :
    Function.Injective (restrictPair B p.proj.ker) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply Subtype.ext; apply inj; change B x.val=B 0; rw [map_zero]
  apply LinearMap.ext; intro y
  obtain ⟨t,rfl⟩ := (p.split alt sym).surjective y
  have h := p.standard alt sym ((0,0),x) t
  change B (p.plane (0,0)+x.val) _=_ at h
  have zero : restrictPair B p.proj.ker x t.2=0 := DFunLike.congr_fun hx t.2
  change B x.val (p.split alt sym t)=0
  simpa only [show p.plane (0,0)=0 from p.plane.map_zero,zero_add,zero_mul,zero] using h

theorem choose_pair (B : DualPair V) (inj : Function.Injective B) (pos : 0<Module.finrank F V) :
    Nonempty (PairData B) := by
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos pos
  obtain ⟨a,ne⟩ := exists_ne (0:V)
  have nz : B a≠0 := fun h => ne (inj (h.trans B.map_zero.symm))
  obtain ⟨b,ne⟩ : ∃ b,B a b≠0 := by by_contra! h; exact nz (LinearMap.ext h)
  exact ⟨⟨a,b,(by decide : ∀ x : F,x≠0 → x=1) _ ne⟩⟩

end Symplectic
end Binary57
