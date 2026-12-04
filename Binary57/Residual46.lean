import Binary57.FourOrbit
import Binary57.ResidualMatch
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem four_missing {I : Type*} [Fintype I] (f : I → Word 4)
    (size : Fintype.card I=11) (inj : Function.Injective f) (nz : ∀ a,f a≠0) :
    ∃ q : Fin 3,∃ T : Word 4 ≃ₗ[F] Word 4,∀ x : Word 4,
      (∃ a,T (f a)=x) ↔ x≠0 ∧ ∀ j,x≠missingLabel q j := by
  classical
  let S := Finset.univ.image f
  have sc : S.card=11 := by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,size]
  have zero : 0∉S := by simpa [S] using nz
  let O := (insert 0 S)ᶜ
  have oc : O.card=4 := by
    rw [Finset.card_compl,Finset.card_insert_of_notMem zero,sc]; decide
  let e : Fin 4 ≃ O := Fintype.equivOfCardEq (by simp [oc])
  let a (p : Fin 4) := (e p).val
  have mem (p) : a p∈O := (e p).property
  obtain ⟨q,T,map⟩ := omitted_orbit a (Subtype.val_injective.comp e.injective) (fun p => by
    have h := mem p; simpa [O] using (fun (z : a p=0) => (Finset.mem_compl.mp h) (z ▸ Finset.mem_insert_self _ _)))
  choose P hP using map
  have pinj : Function.Injective P := by
    intro i j eq; apply e.injective; apply Subtype.ext; apply T.injective
    exact (hP i).trans ((congrArg _ eq).trans (hP j).symm)
  have all := Finite.surjective_of_injective pinj
  refine ⟨q,T,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨b,rfl⟩; refine ⟨fun z => nz b (T.map_eq_zero_iff.mp z),fun j z => ?_⟩
    obtain ⟨p,rfl⟩ := all j
    have eq := T.injective (z.trans (hP p).symm)
    exact Finset.mem_compl.mp (mem p) (Finset.mem_insert_of_mem (eq ▸ Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
  · rintro ⟨xn,not⟩
    let y := T.symm x
    have yn : y≠0 := fun h => xn (T.symm.map_eq_zero_iff.mp h)
    have ys : y∈S := by
      by_contra no
      have o : y∈O := Finset.mem_compl.mpr (by simp [yn,no])
      obtain ⟨p,hp⟩ := e.surjective ⟨y,o⟩
      have ep : a p=y := congrArg Subtype.val hp
      have h := hP p; rw [ep] at h
      exact not _ (by simpa [y] using h)
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp ys
    exact ⟨b,by rw [h]; exact T.apply_symm_apply x⟩

theorem discrete_multiplicity {I K : Type*} [Fintype I] [DecidableEq K]
    (f : I → K) (inj : Function.Injective f) (t : K) :
    (Finset.univ.filter (fun a => f a=t)).card=if ∃ a,f a=t then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨a,rfl⟩ := h
    have e : Finset.univ.filter (fun b => f b=f a)={a} := by ext b; simp [inj.eq_iff]
    simp [e]
  · have e : Finset.univ.filter (fun b => f b=t)=∅ := by ext b; simp; exact fun z => h ⟨_,z⟩
    simp [e]

theorem missing_count0 : ∀ x : Word 4,(Finset.univ.filter (fun p => (show Word 4 from label 6 p)=x)).card=if (x≠0 ∧ ∀ p,x≠missingLabel 0 p) then 1 else 0 := by decide +kernel
theorem missing_count1 : ∀ x : Word 4,(Finset.univ.filter (fun p => (show Word 4 from label 7 p)=x)).card=if (x≠0 ∧ ∀ p,x≠missingLabel 1 p) then 1 else 0 := by decide +kernel
theorem missing_count2 : ∀ x : Word 4,(Finset.univ.filter (fun p => (show Word 4 from label 8 p)=x)).card=if (x≠0 ∧ ∀ p,x≠missingLabel 2 p) then 1 else 0 := by decide +kernel

theorem residual_46_model {I : Type*} [Fintype I] [DecidableEq I] (E : Submodule F (I → F))
    (dim : Module.finrank F E=7) (dimQ : Module.finrank F ((I → F) ⧸ E)=4)
    (size : Fintype.card I=11) (dist : ∀ x∈E,x≠0 → 3≤hammingNorm x) :
    ∃ i : Fin 9,heavyN i=46 ∧ ∃ φ : Word 7 ≃ₗ[F] E,
      ∀ x : Fin 128,hammingNorm (φ (unpack x.val)).val=(modelWeights i)[x.val]! := by
  classical
  let H := checkMap E dimQ
  let h := fun a : I => H (Pi.single a 1)
  have hi : Function.Injective h := check_column_distinct dimQ dist
  have nz (a : I) : h a≠0 := check_column_nonzero dimQ (fun x hx ne => by have := dist x hx ne; omega) a
  obtain ⟨q,T,shape⟩ := four_missing h size hi nz
  let P := T.toLinearMap.comp H
  have ker : P.ker=E := by simp [P,H,LinearMap.ker_comp,check_ker]
  have pinj : Function.Injective (fun a : I => P (Pi.single a 1)) := T.injective.comp hi
  have eq (x : Word 4) : (∃ a,P (Pi.single a 1)=x) ↔ x≠0 ∧ ∀ j,x≠missingLabel q j := shape x
  fin_cases q
  · refine ⟨6,rfl,identify_residual E dim 6 P ker ?_⟩
    intro x; refine (discrete_multiplicity _ pinj x).trans ?_
    refine Eq.trans ?_ (missing_count0 x).symm
    by_cases ex : ∃ a,P (Pi.single a 1)=x
    · rw [if_pos ex]; split
      · rfl
      · rename_i no; exact (no ((eq _).mp ex)).elim
    · rw [if_neg ex]; split
      · rename_i yes; exact (ex ((eq _).mpr yes)).elim
      · rfl
  · refine ⟨7,rfl,identify_residual E dim 7 P ker ?_⟩
    intro x; refine (discrete_multiplicity _ pinj x).trans ?_
    refine Eq.trans ?_ (missing_count1 x).symm
    by_cases ex : ∃ a,P (Pi.single a 1)=x
    · rw [if_pos ex]; split
      · rfl
      · rename_i no; exact (no ((eq _).mp ex)).elim
    · rw [if_neg ex]; split
      · rename_i yes; exact (ex ((eq _).mpr yes)).elim
      · rfl
  · refine ⟨8,rfl,identify_residual E dim 8 P ker ?_⟩
    intro x; refine (discrete_multiplicity _ pinj x).trans ?_
    refine Eq.trans ?_ (missing_count2 x).symm
    by_cases ex : ∃ a,P (Pi.single a 1)=x
    · rw [if_pos ex]; split
      · rfl
      · rename_i no; exact (no ((eq _).mp ex)).elim
    · rw [if_neg ex]; split
      · rename_i yes; exact (ex ((eq _).mpr yes)).elim
      · rfl
end Binary57.Cost
