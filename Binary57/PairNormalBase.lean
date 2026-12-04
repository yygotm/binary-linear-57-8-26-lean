import Binary57.PlaneNormal
namespace Binary57.PairNormal
open Binary58 BinaryBasics CodeArithmetic Symplectic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

abbrev V := Word 6
abbrev Q := planeModel true
abbrev P := stdPair 3 0
def pt (n:Nat):V := fun i=>if n.testBit i.val then 1 else 0
def idx (v:V):Nat := ∑ i:Fin 6,(v i).val*2^i.val

theorem pt_idx : ∀ v:V,pt (idx v)=v := by decide +kernel

def row (a:V):V→ₗ[F] F where
  toFun := P a
  map_add' x y := by simp only [std6_eval,Pi.add_apply]; ring
  map_smul' c x := by simp only [std6_eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
def reflect (a:V):V→ₗ[F] V := LinearMap.id+(row a).smulRight a
theorem refl_apply (a x:V) : reflect a x=x+P a x • a := rfl
theorem refl_twice (a x:V) : reflect a (reflect a x)=x := by
  have z:P a a=0:=by exact (by decide +kernel : ∀ t:V,P t t=0) a
  rcases Binary60.Low.bitCases (P a x) with h|h
  · have u:reflect a x=x:=by rw [refl_apply,h,zero_smul,add_zero]
    rw [u,u]
  · have e:P a (x+a)=1:=by change row a (x+a)=1; rw [map_add,show row a x=1 from h,show row a a=0 from z,add_zero]
    have u:reflect a x=x+a:=by rw [refl_apply,h,one_smul]
    rw [u,refl_apply,e,one_smul,add_assoc,show a+a=0 from (add_eq_zero_iff_eq _ _).mpr rfl,add_zero]
def reflection (a:V):V≃ₗ[F] V :=
  LinearEquiv.ofInvolutive (reflect a) (refl_twice a)

theorem preserves (a:V) (h:Q a=1) (x:V) : Q (reflect a x)=Q x := by
  rcases Binary60.Low.bitCases (P a x) with p|p
  · rw [refl_apply,p,zero_smul,add_zero]
  · rw [refl_apply,p,one_smul]
    have eq:P x a=P a x:=by change stdPair 3 0 x a=stdPair 3 0 a x; rw [std6_eval,std6_eval]; ring
    have t : Q (x+a)=Q x+Q a+P x a := model_add true x a
    rw [t,h,eq,p]; exact (by decide : ∀ b:F,b+1+1=b) _
end Binary57.PairNormal
