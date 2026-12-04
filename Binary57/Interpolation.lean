import Binary57.Supports
namespace Binary57.Cost
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

 

theorem cubic_check {m} {S : Finset (Word m)} {g : Word m → F} (deg : degreeLE 3 g)
    (rows : ∀ b : Finset (Fin m),b.card≤3 → ∑ x ∈ S,mono b x=0) :
    ∑ x ∈ S,g x=0 := by
  obtain ⟨A,d,eq⟩ := anf_of_degree deg
  simp_rw [eq]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun b hb => rows b (d b hb))

theorem forced_reversal {m} {S : Finset (Word m)} {g want : Word m → F} (deg : degreeLE 3 g)
    (rows : ∀ b : Finset (Fin m),b.card≤3 → ∑ x ∈ S,mono b x=0)
    (odd : ∑ x ∈ S,want x=1) : ∃ x ∈ S,g x≠want x := by
  by_contra! h
  have he := Finset.sum_congr rfl h
  rw [cubic_check deg rows,odd] at he
  exact zero_ne_one he

 

theorem charge_bound {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X]
    (S : I → Finset X) (cost base penalty : X → ℕ) (charge : I → ℕ) (bad : X → Prop)
    [DecidablePred bad]
    (forced : ∀ i,∃ x ∈ S i,bad x)
    (budget : ∀ x,(∑ i,if x ∈ S i then charge i else 0) ≤ penalty x)
    (atPoint : ∀ x,base x+(if bad x then penalty x else 0) ≤ cost x) :
    (∑ x,base x)+(∑ i,charge i) ≤ ∑ x,cost x := by
  let pay := fun i x => if bad x ∧ x∈S i then charge i else 0
  have lower (i : I) : charge i ≤ ∑ x,pay i x := by
    obtain ⟨p,hp,hb⟩ := forced i
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=pay i) (fun j _ => Nat.zero_le _) (Finset.mem_univ p)
    simpa only [pay,if_pos (And.intro hb hp)] using h
  have upper (x : X) : (∑ i,pay i x) ≤ if bad x then penalty x else 0 := by
    by_cases h : bad x
    · simpa only [pay,h,true_and,ite_true] using budget x
    · simp [pay,h]
  have L := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => lower i)
  rw [Finset.sum_comm] at L
  have U := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => upper x)
  have P := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => atPoint x)
  rw [Finset.sum_add_distrib] at P
  omega

end Binary57.Cost
