import Binary57.TenOrdering
namespace Binary57.TenComplement
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

abbrev Triple := Fin 3 → Word 2

def encode (x:Triple):Slots→F
  | Sum.inl _=>0
  | Sum.inr (i,j)=>![x i 0,x i 1,x i 0+x i 1] j

def countBlocks (x:Triple):ℕ:=(Finset.univ.filter (fun j=>x j≠0)).card

theorem encode_norm (x:Triple) (b:F):
    (∑ y:Slots,((encode x y+b).val))=if b=0 then 2*countBlocks x else 10-2*countBlocks x := by
  exact (by decide +kernel : ∀ (y:Triple) (a:F),
    (∑ z:Slots,((encode y z+a).val))=if a=0 then 2*countBlocks y else 10-2*countBlocks y) x b

theorem encode_zero (x:Triple): (∀ k,encode x k=0)→x=0:=by
  intro t
  funext i j
  fin_cases j
  · exact t (Sum.inr (i,0))
  · exact t (Sum.inr (i,1))

namespace Ordering
variable {Q:Word 10→ₗ[F] Word 3} {l:Word 3→ₗ[F] F} {par:l.comp Q=parity}
    {f:Fin 4≃{x:Word 3 // l x=1}} {i:Fin 4} (O:Ordering Q l par f i)
    (T:Word 6→ₗ[F] Word 10)

def theta : Word 6→ₗ[F] F := (LinearMap.proj O.center).comp T

def centered : Word 6→ₗ[F] Triple :=
  LinearMap.pi (fun a=>LinearMap.pi (fun b:Fin 2=>
    (LinearMap.proj (O.axis a b.castSucc)).comp T+O.theta T))

theorem reorder (ker:∀ x,Q (T x)=0) (x:Word 6) (k:Slots):
    T x (O.slot k)=encode (O.centered T x) k+O.theta T x := by
  cases k with
  | inl u => cases u; change T x O.center=0+T x O.center; rw [zero_add]
  | inr v =>
    obtain ⟨a,b⟩:=v
    have eq:=O.sum_triple (T x) (ker x) a
    rw [Fin.sum_univ_three] at eq
    change T x (O.slot (Sum.inr (a,b))) =
      ![T x (O.axis a 0)+T x O.center,T x (O.axis a 1)+T x O.center,
        (T x (O.axis a 0)+T x O.center)+(T x (O.axis a 1)+T x O.center)] b+T x O.center
    fin_cases b
    · change _ = (_+T x O.center)+T x O.center
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      rfl
    · change _ = (_+T x O.center)+T x O.center
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      rfl
    · change T x (O.axis a 2) =
        ((T x (O.axis a 0)+T x O.center)+(T x (O.axis a 1)+T x O.center))+T x O.center
      have h:=CharTwo.add_self_eq_zero (T x O.center)
      have h0:=CharTwo.add_self_eq_zero (T x (O.axis a 0))
      have h1:=CharTwo.add_self_eq_zero (T x (O.axis a 1))
      linear_combination eq-h-h0-h1

theorem centered_weight (ker:∀ x,Q (T x)=0) (x:Word 6):
    wt (T x)=if O.theta T x=0 then 2*countBlocks (O.centered T x)
      else 10-2*countBlocks (O.centered T x) := by
  have e:(∑ k:Slots,(T x (O.slot k)).val)=∑ j:Fin 10,(T x j).val :=
    Fintype.sum_equiv O.slot _ _ (fun _=>rfl)
  rw [wt,norm_eq_sum,←e]
  simp only [O.reorder T ker]
  exact encode_norm _ _

theorem centered_bijective (ker:∀ x,Q (T x)=0) (inj:Function.Injective T) (cap:∀ x,wt (T x)≤8):
    Function.Bijective (O.centered T) := by
  have inject : Function.Injective (O.centered T):=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x z
    have h:=O.centered_weight T ker x
    rw [z] at h
    have w:countBlocks 0=0:=by decide
    rw [w] at h
    have t:O.theta T x=0:=by
      by_contra n
      rw [if_neg n] at h
      have b:=cap x
      omega
    apply inj
    rw [map_zero]
    ext j
    obtain ⟨k,rfl⟩:=O.slot.surjective j
    rw [O.reorder T ker,z,t,add_zero]
    cases k with
    | inl _ => rfl
    | inr v => obtain ⟨i,j⟩:=v; fin_cases j <;> (change (0:F)=0 <;> rfl)
  exact (Fintype.bijective_iff_injective_and_card (O.centered T)).mpr ⟨inject,by decide⟩
end Ordering
end Binary57.TenComplement
