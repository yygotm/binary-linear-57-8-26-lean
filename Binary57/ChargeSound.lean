import Binary57.CircuitMeaning
namespace Binary57.Cost
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem list_charges (rows : List Charge) (bad : Nat → Prop) [DecidablePred bad]
    (hit : ∀ e∈rows,∃ x∈e.2,x<128 ∧ bad x) :
    (rows.map Prod.fst).sum≤∑ x : Fin 128,if bad x then charged rows x else 0 := by
  induction rows with
  | nil => simp [charged]
  | cons e rows ih =>
    have old := ih (fun a ha => hit a (List.mem_cons_of_mem _ ha))
    obtain ⟨x,mem,lt,h⟩ := hit e List.mem_cons_self
    have lower := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i : Fin 128 => if bad i ∧ i.val∈e.2 then e.1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨x,lt⟩ : Fin 128))
    simp only [if_pos (And.intro h mem)] at lower
    have row (i : Fin 128) : (if bad i then charged (e::rows) i else 0)=
        (if bad i ∧ i.val∈e.2 then e.1 else 0)+(if bad i then charged rows i else 0) := by
      by_cases b : bad i <;> by_cases m : i.val∈e.2 <;> simp [b,m,charged,List.filter_cons]
    simp only [row,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    exact Nat.add_le_add lower old

theorem point_spec (n q x b : Nat) (j : Bool) (pf : List Nat) :
    let ps := point n q x b pf
    let reversal := (j ^^ ((pf.filter (monomialAt x)).length%2==1))≠ps.2.2
    ps.1+(if reversal then ps.2.1 else 0) = if j then (costs n q x b).2 else (costs n q x b).1 := by
  unfold point; generalize costs n q x b=c
  obtain ⟨a,b⟩ := c; dsimp only
  generalize ((pf.filter (monomialAt x)).length%2==1)=t
  by_cases e : b<a <;> cases t <;> cases j <;> simp [e] <;> omega

theorem prices_at {n q} (w : Array Nat) (x : Fin 128) :
    (prices n q w)[x.val]! = point n q x w[x.val]! (quartics q) := by
  simp [prices,getElem!_pos]

theorem lower_sum {n q} (w : Array Nat) :
    ((prices n q w).toList.map Prod.fst).sum=∑ x : Fin 128,((prices n q w)[x.val]!).1 := by
  simp_rw [prices_at]
  simp only [prices,List.toList_toArray,List.map_map]
  rw [←List.sum_ofFn]
  congr 1

 

theorem sound {n q} (w : Array Nat) (rows : List Charge) (ok : check n q w rows=true)
    (g : Word 7 → F) (degree : degreeLE 3 g) (j : Fin 128 → Bool)
    (sectionBit : ∀ x : Fin 128,g (unpack x.val)=fieldBit ((j x) ^^ (((quartics q).filter (monomialAt x.val)).length%2==1))) :
    (if n=48 then 31 else 50) <
      ∑ x : Fin 128,if j x then (costs n q x w[x.val]!).2 else (costs n q x w[x.val]!).1 := by
  let ps := prices n q w
  let bad := fun x => g (unpack x)≠fieldBit (ps[x]!.2.2)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,all⟩,cap⟩,excess⟩ := ok
  have h := list_charges rows bad (fun e he => detected ps e (List.all_eq_true.mp all _ he) g degree)
  have lim (x : Fin 128) : charged rows x≤ps[x.val]!.2.1 :=
    of_decide_eq_true (List.all_eq_true.mp cap x.val (List.mem_range.mpr x.isLt))
  have pay := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 128))) (fun x _ => show
      (if bad x.val then charged rows x.val else 0) ≤ (if bad x.val then ps[x.val]!.2.1 else 0) by
        split_ifs; exact lim x; rfl)
  have pointwise (x : Fin 128) : ps[x.val]!.1+(if bad x.val then ps[x.val]!.2.1 else 0)=
        if j x then (costs n q x w[x.val]!).2 else (costs n q x w[x.val]!).1 := by
    have inj : Function.Injective fieldBit := by decide
    simp only [bad,sectionBit,ne_eq,inj.eq_iff,ps,prices_at]
    exact point_spec _ _ _ _ _ _
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => pointwise x)
  rw [Finset.sum_add_distrib] at total; rw [lower_sum] at excess
  change _ < (∑ x : Fin 128,ps[x.val]!.1)+_ at excess
  omega
end Binary57.Cost
