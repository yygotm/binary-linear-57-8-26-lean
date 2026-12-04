import Binary57.NineOneAffinePairs
import Binary57.NineOneAggregate
namespace Binary57.NineOneAggregate
open BinaryBasics CodeArithmetic
open Chart Chart.OneProjection Chart.OneProjection.AffineOmega
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000

def bits4 (a:Fin 16):Word 4:=AffineOmega.bits a.val

def value4 (x:Word 4):Fin 16:=
  ⟨(x 0).val+2*(x 1).val+4*(x 2).val+8*(x 3).val,by
    have a:((x 0).val)<2:=(x 0).val_lt
    have b:((x 1).val)<2:=(x 1).val_lt
    have c:((x 2).val)<2:=(x 2).val_lt
    have d:((x 3).val)<2:=(x 3).val_lt
    omega⟩

def labels : Fin 16 ≃ Word 4 where
  toFun:=bits4
  invFun:=value4
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel

def normalLin : Word 4→ₗ[F] Word 4 :=
  (LinearMap.proj (0:Fin 4):Word 4→ₗ[F] F).smulRight (omegaPoint 0)+
  (LinearMap.proj (1:Fin 4):Word 4→ₗ[F] F).smulRight (omegaPoint 1)+
  (LinearMap.proj (2:Fin 4):Word 4→ₗ[F] F).smulRight (omegaPoint 3)+
  (LinearMap.proj (3:Fin 4):Word 4→ₗ[F] F).smulRight (omegaPoint 4)

noncomputable def normal : Word 4≃ₗ[F] Word 4 :=
  LinearEquiv.ofBijective normalLin (by decide +kernel)

theorem numeric_q : ∀ w:Fin 16,(hyp4 (normalLin (bits4 w))).val=hyp w.val:=by decide +kernel

theorem numeric_t : ∀ (t:Fin 2) (w:Fin 16),
    let y:=normalLin (bits4 w)
    let a:=omegaPoint 0+omegaPoint 1
    let b:=if t=0 then omegaPoint 0+omegaPoint 2 else omegaPoint 2+omegaPoint 3
    (insideBit a y 1).val+(insideBit b y 1).val=
      (polar (pairDiff t).1 w.val+hyp (pairDiff t).1)%2+
      (polar (pairDiff t).2 w.val+hyp (pairDiff t).2)%2 := by decide +kernel

theorem eval_affine : ∀ (x:Word 4) (b:F) (w:Fin 16),
    (dot (bits4 w) x+b).val=affine ((value4 x).val+16*b.val) w.val :=by decide +kernel

theorem affine_index (g:Word 4→F) (dg:degreeLE 1 g) :
    ∃ a:Fin 32,∀ w:Fin 16,(g (bits4 w)).val=affine a.val w.val := by
  obtain ⟨x,e⟩:=Binary60.affine_character dg
  let a:Fin 32:=⟨(value4 x).val+16*(g 0).val,by
    have w:((g 0).val)<2:=(g 0).val_lt
    have x0:((value4 x).val)<16:=(value4 x).isLt
    omega⟩
  refine ⟨a,fun w=>?_⟩
  rw [e]
  exact eval_affine x (g 0) w

theorem numeric_bit_sum :
    ∀ (a b:F),(a+b).val=(a.val+b.val)%2:=by decide

theorem sum_bit {S:Type*} [AddCommMonoid S] (f:F→S):∑ b:F,f b=f 0+f 1:=by
  rw [show (Finset.univ:Finset F)={0,1} by decide,Finset.sum_pair zero_ne_one]

end Binary57.NineOneAggregate
