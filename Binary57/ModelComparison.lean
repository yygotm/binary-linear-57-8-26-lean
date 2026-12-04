import Binary57.SymplecticCode
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (monoDegBound mulDeg addDeg constDeg)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def fModel {m n} (L : Word m →ₗ[F] Word n) (x : Word m) := heightParity (L x)
def qModel {m n} (L : Word m →ₗ[F] Word n) (x : Word m) := halfBit (L x)

theorem same_polar {m n N} (L : Word m →ₗ[F] Word n) (K : Word m →ₗ[F] Word N)
    (he : ∀ x,2∣wt (L x)) (ke : ∀ x,2∣wt (K x))
    (equal : ∀ x y,dot (L x) (L y)=dot (K x) (K y)) :
    degreeLE 3 (fun x => fModel L x-fModel K x) ∧ degreeLE 1 (fun x => qModel L x-qModel K x) := by
  have calc4 {n} (P : Word m →ₗ[F] Word n) (ee : ∀ x,2∣wt (P x)) (a b c d x : Word m) :
      diff d (diff c (diff b (diff a (fModel P)))) x=dot (P a) (P b)*dot (P c) (P d)+
        dot (P a) (P c)*dot (P b) (P d)+dot (P a) (P d)*dot (P b) (P c) := by
    have even (y : P.range) : 2∣wt y.val := by rcases y with ⟨_,z,rfl⟩; exact ee z
    have h := fourth_polarization even (P.rangeRestrict a) (P.rangeRestrict b) (P.rangeRestrict c)
      (P.rangeRestrict d) (P.rangeRestrict x)
    simpa only [diff,←map_add,fModel,LinearMap.codRestrict_apply,LinearMap.rangeRestrict] using h
  have calc2 {n} (P : Word m →ₗ[F] Word n) (ee : ∀ x,2∣wt (P x)) (a b x : Word m) :
      diff b (diff a (qModel P)) x=dot (P b) (P a) := by
    have even (y : P.range) : 2∣wt y.val := by rcases y with ⟨_,z,rfl⟩; exact ee z
    have add (u v) : qModel P (u+v)=qModel P u+qModel P v+dot (P u) (P v) := by
      have h := halfBit_add even (P.rangeRestrict u) (P.rangeRestrict v)
      simpa only [qModel,map_add,Submodule.coe_add,LinearMap.codRestrict_apply,LinearMap.rangeRestrict] using h
    simp only [diff,add,map_add,dot_add_left]; ring
  constructor
  · intro a b c d x
    have hl := calc4 L he a b c d x
    have hr := calc4 K ke a b c d x
    simp_rw [equal] at hl
    simp only [diff] at hl hr ⊢; linear_combination hl-hr
  · intro a b x
    have hl := calc2 L he a b x; have hr := calc2 K ke a b x
    rw [equal] at hl
    simp only [diff] at hl hr ⊢; linear_combination hl-hr

theorem fModel_deg {m n} (K : Word m →ₗ[F] Word n) (ke : ∀ x,2∣wt (K x)) : degreeLE 4 (fModel K) := by
  have even (x : K.range) : 2∣wt x.val := by rcases x with ⟨_,z,rfl⟩; exact ke z
  change degreeLE 4 ((fun y : K.range => heightParity y.val) ∘ K.rangeRestrict.toAddMonoidHom)
  exact degree_precomp 4 K.rangeRestrict.toAddMonoidHom _ (height_degree even)

theorem qModel_deg {m n} (K : Word m →ₗ[F] Word n) (ke : ∀ x,2∣wt (K x)) : degreeLE 2 (qModel K) := by
  have even (x : K.range) : 2∣wt x.val := by rcases x with ⟨_,z,rfl⟩; exact ke z
  change degreeLE 2 ((fun y : K.range => halfBit y.val) ∘ K.rangeRestrict.toAddMonoidHom)
  exact degree_precomp 2 K.rangeRestrict.toAddMonoidHom _ (halfWeight_degree K.range even)

theorem eval_comparison {a b p q : M → F} (a4 : degreeLE 4 a) (p2 : degreeLE 2 p)
    (f3 : degreeLE 3 (fun x => b x-a x)) (q1 : degreeLE 1 (fun x => q x-p x)) :
    mass b%4=mass a%4 ∧ ∀ s i j,layerGram (indicatorLayer b q s) i j=layerGram (indicatorLayer a p s) i j := by
  have e : (fun x => a x+(b x-a x))=b := funext fun x => by abel
  have d : (fun x => p x+(q x-p x))=q := funext fun x => by abel
  have hm := quartic_mass_mod a4 f3
  rw [e] at hm
  refine ⟨hm,fun s i j => ?_⟩
  have layer := layer_difference a4 p2 f3 q1 s
  rw [e,d] at layer
  exact gram_unchanged layer i j

theorem comparison8 {n N} (L : M →ₗ[F] Word n) (K : M →ₗ[F] Word N)
    (he : ∀ x,2∣wt (L x)) (ke : ∀ x,2∣wt (K x))
    (equal : ∀ x y,dot (L x) (L y)=dot (K x) (K y)) :
    mass (fModel L)%4=mass (fModel K)%4 ∧ ∀ s i j,
      layerGram (indicatorLayer (fModel L) (qModel L) s) i j=layerGram (indicatorLayer (fModel K) (qModel K) s) i j := by
  obtain ⟨f3,q1⟩ := same_polar L K he ke equal
  exact eval_comparison (fModel_deg K ke) (qModel_deg K ke) f3 q1
end Binary57.Symplectic
