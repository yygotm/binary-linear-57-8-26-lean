import Binary57.ScalarFamilyClassify
import Binary57.ScalarHighCut
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks JointCheck EvenAux
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

variable {r d:ℕ} {A:ScalarFamily r d}

def highFloor (I:FamilyIndex A) (n b:Fin 3→ℕ) (roots:Fin 3→Fin 3) (p:Fin 63):ℤ :=
  if A.height p.succ<4 then 0 else
    cutLower (2*A.h+1) (A.height p.succ) (A.bit p.succ).val
      (if A.height p.succ%2=0 then ∑ g:Fin 3,I.parity A (n g) (b g) p.succ else 0) roots

def highTotal (I:FamilyIndex A) (n b:Fin 3→ℕ) (roots:Fin 3→Fin 3):ℤ :=
  ∑ p:Fin 63,highFloor I n b roots p

def Compatible (I:FamilyIndex A) (n b:Fin 3→ℕ) : Prop :=
  ∀ i:Fin 63,A.height i.succ%2=0→(∑ g:Fin 3,I.parity A (n g) (b g) i.succ)%2=0

instance (I:FamilyIndex A) (n b:Fin 3→ℕ) : Decidable (Compatible I n b) := by
  unfold Compatible; infer_instance

def profileBudget (A:ScalarFamily r d) (n:Fin 3→ℕ):ℤ :=
  ∑ g:Fin 3,A.budget (n g)

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D A.mass) (V:A.Valid)

theorem actual_family_high (I:FamilyIndex A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=2*A.h+1) (cap:∀ x:C,wt x.val≤42)
    (q:∀ i:Fin 63,D.qBase (M.coord (point i))=A.bit i.succ)
    (roots rel:Fin 3→Fin 3) (known:∀ g:Fin 3,(rel g).val=D.ht 0 (threeDirections g))
    (per:(List.ofFn rel).Perm (List.ofFn roots))
    (perm:Fin 3≃Fin 3) (n b:Fin 3→ℕ)
    (P:∀ g:Fin 3,Fit M (A.slice V) A.side (threeDirections (perm g)))
    (bits:∀ g i,((P g).half (point i):F).val=I.parity A (n g) (b g) i.succ) :
    Compatible I n b ∧
      highTotal I n b roots≤∑ g:Fin 3,∑ x∈Finset.univ.erase 0,
        if 4≤A.mass x then D.loss (M.coord x) (threeDirections (perm g)) else 0 := by
  have mass (i:Fin 63):D.layerMass (M.coord (point i))=A.height i.succ:=
    (M.off (point i) (point_ne i)).trans (A.mass_point i)
  have evb (i:Fin 63) (e:A.height i.succ%2=0):(A.mass (point i):F)=0:=by
    rw [A.mass_point]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero e)
  have real (g:Fin 3) (i:Fin 63) (e:A.height i.succ%2=0) :
      I.parity A (n g) (b g) i.succ=((D.halfMass (M.coord (point i)) (threeDirections (perm g)):F).val) := by
    rw [←bits g i]
    exact congrArg ZMod.val (fit_bits I i (fun g=>(P g).half)
      (fun g=>D.halfMass (M.coord (point i)) (threeDirections (perm g))) (evb i e)
      (fun g=>(P g).orient (point i)) g)
  have plist (i:Fin 63) (e:A.height i.succ%2=0) :
      (∑ g:Fin 3,I.parity A (n g) (b g) i.succ)=
        ∑ g:Fin 3,((D.halfMass (M.coord (point i)) (threeDirections g):F).val) := by
    simp only [fun g=>real g i e]
    exact Equiv.sum_comp perm (fun g=>((D.halfMass (M.coord (point i)) (threeDirections g):F).val))
  refine ⟨fun i e=>?_,?_⟩
  · rw [plist i e,Fin.sum_univ_three]
    exact (by decide : ∀ x y z:F,x+y+z=0→(x.val+y.val+z.val)%2=0)
      _ _ _ (three_bits M (point i))
  unfold highTotal
  have eq (g:Fin 3):
      (∑ x∈Finset.univ.erase (0:Word 6),
        if 4≤A.mass x then D.loss (M.coord x) (threeDirections (perm g)) else 0)=
      ∑ i:Fin 63,if 4≤A.height i.succ then D.loss (M.coord (point i)) (threeDirections (perm g)) else 0:=by
    rw [←sum_nonzero (fun x=>if 4≤A.mass x then D.loss (M.coord x) (threeDirections (perm g)) else 0)]
    simp only [A.mass_point]
    apply Finset.sum_congr rfl (fun i _=>?_)
    have a: ((4:ℕ):ℤ)≤(A.height i.succ:ℤ) ↔ 4≤A.height i.succ := Int.ofNat_le
    exact if_congr a rfl rfl
  simp only [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  unfold highFloor
  by_cases lo:A.height i.succ<4
  · rw [if_pos lo]
    simp only [show ¬4≤A.height i.succ by omega,ite_false,Finset.sum_const_zero]
    exact le_rfl
  rw [if_neg lo]
  simp only [show 4≤A.height i.succ by omega,ite_true]
  rw [Equiv.sum_comp perm (fun g=>D.loss (M.coord (point i)) (threeDirections g))]
  have bound:=actual_high_cost D hk hd ev hf hi br hr empty _ m (by omega) cap (M.coord (point i))
    (M.coord.map_ne_zero_iff.mpr (point_ne i)) (A.height i.succ) (mass i) roots rel known per
  rw [q i] at bound
  by_cases e:A.height i.succ%2=0
  · rw [if_pos e,plist i e]
    exact bound
  · rw [if_neg e]
    have cut (o:ℕ):cutLower (2*A.h+1) (A.height i.succ) (A.bit i.succ).val o roots=
        cutLower (2*A.h+1) (A.height i.succ) (A.bit i.succ).val 0 roots := by
      unfold cutLower
      have h:cutsOK (2*A.h+1) (A.height i.succ) (A.bit i.succ).val o roots=
          cutsOK (2*A.h+1) (A.height i.succ) (A.bit i.succ).val 0 roots := by
        funext t
        simp [cutsOK,e]
      rw [h]
    rw [cut _] at bound
    exact bound

end Binary57.LocalPrices
