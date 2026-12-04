import Binary57.EllipticSupport
import Binary57.PlaneSupport
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open Binary60.Low (supp mem_supp bitCases)
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 450000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

include A in
theorem nonsingular_support (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val)
    (ell : delta C=96) (top : ∀ x : C,wt x.val≤48) :
    ∃ x : C,halfBit x.val=1 ∧ heightParity x.val=1 := by
  by_contra! no
  have van (z : V) (hz : z∈edges D) (u : V) : heightParity (D.word z u).val=0 := by
    apply (bitCases _).resolve_right; apply no
    rw [D.q_fibre hk ev ell]; exact (bitCases _).resolve_left (Finset.mem_filter.mp hz).2
  obtain ⟨t,twist⟩ := A.empty_twist hk hd ev ell top van
  let H (i : Fin 5) (u : V) := D.fibreH (A.pt i).val u
  let f (i : Fin 5) (u : V) : F := (H i u:F)
  have positive (i : Fin 5) (u : V) : 0≤H i u := (D.height_bounds_frame hk hd ev ell top
    (z:=(A.pt i).val) (u:=u) (fun h => (Finset.mem_erase.mp (A.pt i).property).1 (congrArg Prod.fst h))).1
  have lower (i : Fin 5) : 8≤∑ u,H i u := by
    have row (u : V) : (f i u).val+(f i (u+t)).val=1 :=
      (by decide : ∀ a b:F,b-a=1 → a.val+b.val=1) _ _ (twist i u)
    have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => row u)
    have shift : (∑ u,(f i (u+t)).val)=∑ u,(f i u).val := Equiv.sum_comp (Equiv.addRight t) (fun u => (f i u).val)
    rw [Finset.sum_add_distrib,shift] at e
    simp only [Finset.sum_const,Finset.card_univ,show Fintype.card V=16 by decide,nsmul_eq_mul,mul_one] at e
    have each (u : V) : ((f i u).val:ℤ)≤H i u := by
      have nn := positive i u
      by_cases eq : H i u=0
      · simp [f,eq]
      · have v := (f i u).val_lt; change (f i u).val<2 at v; omega
    have z := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => each u)
    rw [←Nat.cast_sum] at z; omega
  let m := (D.group 0).card
  have ub := D.constant_bound hk hd ev ell
  change m≤4 at ub
  have each (p : Fin 57) : (∑ i : Fin 5,(D.phase p (A.pt i).val).val)≤4 := by
    let bits (i : Fin 5) := D.phase p (A.pt i).val
    have parity : ∑ i,bits i=0 := by dsimp only [bits]; rw [←map_sum,A.points_sum,map_zero]
    exact (by decide +kernel : ∀ x : Word 5,(∑ i,x i)=0 → (∑ i,(x i).val)≤4) bits parity
  have total : (∑ i : Fin 5,D.constCount (A.pt i).val)≤4*m := by
    simp only [Chart.constCount]; rw [Finset.sum_comm]
    have e := Finset.sum_le_sum (s:=D.group 0) (fun p _ => each p)
    simpa [m,mul_comm] using e
  have q (i : Fin 5) := (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt i).property).2).2
  have bound (i : Fin 5) : 8≤2-2*(m:ℤ)+4*(D.constCount (A.pt i).val:ℤ) := by
    have h := lower i
    change 8≤∑ u,D.fibreH (A.pt i).val u at h
    rw [D.height_sum_frame hk ev ell,q,show (0:F).val=0 by decide] at h; simpa [m] using h
  have eq := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum] at eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  omega

end Binary57.FiveFrame
