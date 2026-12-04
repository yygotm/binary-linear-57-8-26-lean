import Binary57.HeavyWord
import Mathlib.LinearAlgebra.Quotient.Basic
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
 
noncomputable def outsideL {n} {C : BinaryCode n} (c : C) : C →ₗ[F] ((outside c.val) → F) :=
  LinearMap.pi fun i => lincol C i.val

theorem outside_wt {n} {C : BinaryCode n} (c x : C) :
    hammingNorm (outsideL c x)=wt (puncture c.val C x) := by
  have normAny {I : Type} [Fintype I] (a : I → F) : hammingNorm a=∑ i,(a i).val := by
    rw [hammingNorm,Finset.card_filter]; exact Finset.sum_congr rfl (fun i _ =>
      (by decide : ∀ x : F,(if x≠0 then 1 else 0)=x.val) _)
  rw [normAny,wt,norm_eq_sum]
  change (∑ i : outside c.val,(x.val i.val).val)=_
  rw [Finset.sum_coe_sort (outside c.val) (fun i : Fin n => (x.val i).val)]
  change (∑ i∈outside c.val,(x.val i).val)=∑ i,(if c.val i=0 then x.val i else 0).val
  simp only [outside,Finset.sum_filter]; exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp)

theorem outside_val {n} {C : BinaryCode n} (c x : C) (ev : 2∣wt x.val) :
    (hammingNorm (outsideL c x):F)=dot x.val c.val := by
  unfold dot; rw [outside_wt,←overlap_mod]
  have eq : wt (puncture c.val C x)+overlap x.val c.val=wt x.val := by
    simp only [wt,norm_eq_sum,overlap,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      (by decide : ∀ a b : F,(if b=0 then a else 0).val+(a*b).val=a.val) _ _)
  have h := congrArg (fun a : ℕ => (a:F)) eq
  rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ 2).mpr ev] at h
  exact (by decide : ∀ a b : F,a+b=0 → a=b) _ _ h

theorem outside_ker {n d} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (c : C) (cn : c≠0) (small : wt c.val<2*d) (x : C) :
    outsideL c x=0 ↔ x=0 ∨ x=c := by
  have ker := residual_ker hd c small
  have eq : outsideL c x=0 ↔ puncture c.val C x=0 := by
    rw [←hammingNorm_eq_zero,←hammingNorm_eq_zero,outside_wt]
  rw [eq]
  constructor
  · intro h; have hx : x∈(puncture c.val C).ker := h
    rw [ker,Submodule.mem_span_singleton] at hx; obtain ⟨a,rfl⟩ := hx
    rcases (by decide : ∀ u : F,u=0 ∨ u=1) a with rfl|rfl <;> simp
  · rintro (h|h)
    · rw [h,map_zero]
    · rw [h,self_puncture]

theorem outside_odd {C : BinaryCode 57} (ev : ∀ x : C,2∣wt x.val) {c : C} (nr : c∉radical C) :
    ∃ x : C,(hammingNorm (outsideL c x):F)=1 := by
  by_contra! no
  apply nr; intro x; rw [←outside_val c x (ev x)]
  exact (by decide : ∀ b : F,b≠1 → b=0) _ (no _)

theorem outside_projective {n} {C : BinaryCode n} (c : C) (hf : full C) (hi : Function.Injective (column C)) :
    let E := (outsideL c).range
    (∀ i : outside c.val,∃ x : E,x.val i≠0) ∧
    (∀ i j : outside c.val,i≠j → ∃ x : E,x.val i≠x.val j) := by
  dsimp only
  constructor
  · intro i; by_contra! no; apply hf i; ext x
    exact no ⟨outsideL c x,x,rfl⟩
  · intro i j ne; by_contra! no; apply ne; apply Subtype.ext; apply hi; ext x
    exact no ⟨outsideL c x,x,rfl⟩

 


noncomputable def checkMap {I : Type*} [Fintype I] (E : Submodule F (I → F))
    {k : ℕ} (dim : Module.finrank F ((I → F) ⧸ E)=k) : (I → F) →ₗ[F] Word k :=
  ((FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show Module.finrank F ((I → F) ⧸ E)=Module.finrank F (Word k) by rw [dim,Module.finrank_fin_fun])).some.toLinearMap).comp E.mkQ

theorem check_ker {I : Type*} [Fintype I] (E : Submodule F (I → F)) {k}
    (dim : Module.finrank F ((I → F) ⧸ E)=k) : (checkMap E dim).ker=E := by
  unfold checkMap; simp [LinearMap.ker_comp]

theorem check_column_nonzero {I : Type*} [Fintype I] [DecidableEq I] {E : Submodule F (I → F)} {k}
    (dim : Module.finrank F ((I → F) ⧸ E)=k) (lo : ∀ x∈E,x≠0 → 2≤hammingNorm x)
    (i : I) : checkMap E dim (Pi.single i 1)≠0 := by
  intro zero
  have h : Pi.single i (1:F)∈E := check_ker E dim ▸ (show Pi.single i (1:F)∈(checkMap E dim).ker from zero)
  have one : hammingNorm (Pi.single i (1:F) : I → F)=1 := by
    unfold hammingNorm; have e : (Finset.univ.filter (fun t => (Pi.single i (1:F) : I → F) t≠0))={i} := by ext t; by_cases a : i=t <;> simp [Pi.single_apply,a,eq_comm];
    rw [e,Finset.card_singleton]
  exact (by omega : ¬2≤hammingNorm (Pi.single i (1:F) : I → F)) (lo _ h (by intro e; simp [e] at one))

theorem check_column_distinct {I : Type*} [Fintype I] [DecidableEq I] {E : Submodule F (I → F)} {k}
    (dim : Module.finrank F ((I → F) ⧸ E)=k) (lo : ∀ x∈E,x≠0 → 3≤hammingNorm x) :
    Function.Injective (fun i : I => checkMap E dim (Pi.single i 1)) := by
  intro i j eq; by_contra ne
  change checkMap E dim (Pi.single i 1)=checkMap E dim (Pi.single j 1) at eq
  let x : I → F := Pi.single i 1+Pi.single j 1
  have z : checkMap E dim x=0 := by rw [show x=_ from rfl,map_add,eq]; funext p; exact (by decide : ∀ t : F,t+t=0) _
  have mem : x∈E := check_ker E dim ▸ (show x∈(checkMap E dim).ker from z)
  have wt2 : hammingNorm x=2 := by
    unfold hammingNorm; change (Finset.univ.filter (fun t => x t≠0)).card=2
    have e : (Finset.univ.filter (fun t => x t≠0))={i,j} := by
      ext t; by_cases a : i=t <;> by_cases b : j=t <;> simp_all only [x,Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply,Pi.single_apply,Finset.mem_insert,Finset.mem_singleton,ite_true,ite_false] <;> simp_all [eq_comm]
    rw [e]; simp [ne]
  have h := lo x mem (fun e => by simpa [e] using wt2)
  omega
end Binary57
