import Binary57.MaskMeaning
namespace Binary57.Cost
open BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem cubic_basis_point : ∀ S : Finset (Fin 7),S.card≤3 →
    packSet S ∈ monomials 7 3 ∧ ∀ x : Fin 128,
      fieldBit (monomialAt x.val (packSet S))=mono S (unpack x.val) := by decide +kernel

def rowSum (r : List Nat) (f : Nat → F) := (r.map f).sum

theorem count_row (r : List Nat) (f : Nat → Bool) :
    rowSum r (fun x => fieldBit (f x))=((r.filter f).length:F) := by
  induction r with
  | nil => simp [rowSum]
  | cons x r ih =>
    cases e : f x <;> simp [rowSum,List.filter_cons,e,fieldBit,rowSum] at ih ⊢ <;> simp [ih,add_comm]

theorem row_congr {r : List Nat} {f g : Nat → F} (e : ∀ x∈r,f x=g x) : rowSum r f=rowSum r g := by
  unfold rowSum; rw [List.map_congr_left e]

theorem row_exchange (r : List Nat) {I} (S : Finset I) (f : Nat → I → F) :
    rowSum r (fun x => ∑ i∈S,f x i)=∑ i∈S,rowSum r (fun x => f x i) := by
  induction r with
  | nil => simp [rowSum]
  | cons x r ih =>
    change (∑ i∈S,f x i)+rowSum r _ = ∑ i∈S,(f x i+rowSum r _)
    rw [Finset.sum_add_distrib,ih]

theorem detected (ps : Array PointPrice) (e : Charge) (ok : goodRow ps e=true)
    (g : Word 7 → F) (deg : degreeLE 3 g) :
    ∃ x ∈ e.2,x<128 ∧ g (unpack x)≠fieldBit (ps[x]!.2.2) := by
  simp only [goodRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨small,_nd⟩,odd⟩,monoOK⟩ := ok
  have bound (x : Nat) (hx : x∈e.2) : x<128 := of_decide_eq_true (List.all_eq_true.mp small x hx)
  obtain ⟨S,le,rep⟩ := anf_of_degree deg
  have cols (t) (ht : t∈S) : rowSum e.2 (fun x => mono t (unpack x))=0 := by
    obtain ⟨hm,pt⟩ := cubic_basis_point t (le _ ht)
    have num := List.all_eq_true.mp monoOK _ hm
    have z : ((e.2.filter (fun x => monomialAt x (packSet t))).length:F)=0 := by
      apply (ZMod.natCast_eq_zero_iff _ 2).mpr
      exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp num)
    rw [← count_row] at z
    exact (row_congr (fun x hx => (pt ⟨x,bound x hx⟩).symm)).trans z
  have actual : rowSum e.2 (fun x => g (unpack x))=0 := by
    simp_rw [rep]; rw [row_exchange]; exact Finset.sum_eq_zero cols
  have pref : rowSum e.2 (fun x => fieldBit (ps[x]!.2.2))≠0 := by
    rw [count_row]; intro h; have := (ZMod.natCast_eq_zero_iff _ 2).mp h; omega
  by_contra! no
  exact pref ((row_congr (fun x hx => (no x hx (bound x hx)).symm)).trans actual)

theorem minClass_le {s p j u : Nat} {xs : List Nat} (mem : u∈xs) (par : u%2=p) (h : u/2%2=j) :
    minClass s p j xs≤u*(s-u) := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    change (if x%2=p ∧ x/2%2=j then min _ (minClass s p j xs) else minClass s p j xs)≤_
    rcases List.mem_cons.mp mem with rfl|member
    · simp [par,h]
    · split_ifs
      · exact (min_le_right _ _).trans (ih member)
      · exact ih member

theorem price_lower {n q x b u : Nat} (nz : x≠0) (ub : u≤b-(52-n)/2)
    (p : u%2=if layerValue n q x then 0 else 1) :
    (if u/2%2=0 then (costs n q x b).1 else (costs n q x b).2) ≤ u*(b-(52-n)/2-u) := by
  simp only [costs,if_neg nz]
  by_cases h : u/2%2=0
  · rw [if_pos h]; exact minClass_le (List.mem_range.mpr (by omega)) p h
  · rw [if_neg h]; exact minClass_le (List.mem_range.mpr (by omega)) p (by omega)
end Binary57.Cost
