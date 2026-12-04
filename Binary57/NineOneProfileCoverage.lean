import Binary57.NineOneAggregateSound
namespace Binary57.NineOneAggregate
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000

def rankZeroProfile (t:Fin 2) (i j k d:ℕ):Bool × ℕ × List Row :=
  addProfile t 0 d true (fun w=>if affine i w=1 ∨ affine j w=1 ∨ affine k w≠hyp w then [4] else [0,8])

def rankTwoProfile (t:Fin 2) (alpha k d:ℕ):Bool × ℕ × List Row :=
  addProfile t alpha d false (fun w=>if (alpha*hyp w+affine k w)%2=1 then [4] else [2,6])

theorem rankZero_mem (t:Fin 2) (i j k d:ℕ)
    (i32:i<32) (j32:j<32) (k32:k<32) (d12:d=1 ∨ d=2)
    (il:∀ w<16,mass t w<4→affine i w=0) (jl:∀ w<16,mass t w<4→affine j w=0)
    (kl:∀ w<16,mass t w<4→affine k w=hyp w) (isFit:feasible (rankZeroProfile t i j k d)=true):
    rankZeroProfile t i j k d∈types t := by
  have elem:rankZeroProfile t i j k d∈typesZero t:=by
    unfold typesZero
    apply List.mem_flatMap.mpr
    refine ⟨i,?_,?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr i32,?_⟩
      apply List.all_eq_true.mpr
      intro w mw
      obtain ⟨v,h⟩:=List.mem_filter.mp mw
      exact beq_iff_eq.mpr (il w (List.mem_range.mp v) (of_decide_eq_true h))
    · apply List.mem_flatMap.mpr
      refine ⟨j,?_,?_⟩
      · apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr j32,?_⟩
        apply List.all_eq_true.mpr
        intro w mw
        obtain ⟨v,h⟩:=List.mem_filter.mp mw
        exact beq_iff_eq.mpr (jl w (List.mem_range.mp v) (of_decide_eq_true h))
      · apply List.mem_flatMap.mpr
        refine ⟨k,?_,?_⟩
        · apply List.mem_filter.mpr
          refine ⟨List.mem_range.mpr k32,?_⟩
          apply List.all_eq_true.mpr
          intro w mw
          obtain ⟨v,h⟩:=List.mem_filter.mp mw
          exact beq_iff_eq.mpr (kl w (List.mem_range.mp v) (of_decide_eq_true h))
        · exact List.mem_map.mpr ⟨d,by simpa using d12,rfl⟩
  rw [types,List.mem_eraseDups,List.mem_filter]
  exact ⟨List.mem_append_left _ elem,isFit⟩

theorem rankTwo_mem (t:Fin 2) (alpha k d:ℕ)
    (a01:alpha=0 ∨ alpha=1) (k32:k<32) (d12:d=1 ∨ d=2)
    (pos:∀ w<16,0<mass t w)
    (kl:∀ w<16,mass t w<4→(alpha*hyp w+affine k w)%2=0)
    (isFit:feasible (rankTwoProfile t alpha k d)=true):
    rankTwoProfile t alpha k d∈types t := by
  have elem:rankTwoProfile t alpha k d∈typesTwo t:=by
    unfold typesTwo
    have nz : ¬ (coord.any fun w=>mass t w==0)=true := by
      rintro h
      obtain ⟨x,m,h⟩:=List.any_eq_true.mp h
      have p:=pos x (List.mem_range.mp m)
      rw [beq_iff_eq.mp h] at p
      omega
    rw [if_neg nz]
    apply List.mem_flatMap.mpr
    refine ⟨alpha,by simpa using a01,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨k,List.mem_range.mpr k32,?_⟩
    have c : ((coord.filter (fun w=>mass t w<4)).all (fun w=>((alpha*hyp w+affine k w)%2)==0))=true := by
      apply List.all_eq_true.mpr
      intro w mw
      obtain ⟨v,h⟩:=List.mem_filter.mp mw
      exact beq_iff_eq.mpr (kl w (List.mem_range.mp v) (of_decide_eq_true h))
    let fn := fun d=>rankTwoProfile t alpha k d
    change rankTwoProfile t alpha k d ∈ (if
      ((coord.filter (fun w=>mass t w<4)).all (fun w=>((alpha*hyp w+affine k w)%2)==0))=true
      then [1,2].map fn else [])
    simpa only [if_pos c] using (List.mem_map.mpr ⟨d,by simpa using d12,rfl⟩ :
      rankTwoProfile t alpha k d∈[1,2].map fn)
  rw [types,List.mem_eraseDups,List.mem_filter]
  exact ⟨List.mem_append_right _ elem,isFit⟩

theorem insertRow_perm (r:Row) (rs:List Row): (insertRow r rs).Perm (r::rs) := by
  induction rs with
  | nil => rfl
  | cons s ss IH =>
    rw [insertRow]
    split
    · exact (IH.cons s).trans (List.Perm.swap _ _ _)
    · rfl

theorem sortRows_perm (rs:List Row):(sortRows rs).Perm rs := by
  induction rs with
  | nil => rfl
  | cons r rs IH =>
    exact (insertRow_perm r (sortRows rs)).trans (IH.cons r)

theorem plus_assoc (a b c:Totals):plus (plus a b) c=plus a (plus b c) := by
  cases a; cases b; cases c; simp [plus,Nat.add_assoc]

theorem plus_comm (a b:Totals):plus a b=plus b a := by
  cases a; cases b; simp [plus,Nat.add_comm]

theorem PickTotals.perm {rs ss:List Row} (p:rs.Perm ss) {a c:Totals}
    (h:PickTotals rs a c):PickTotals ss a c := by
  induction p generalizing a c with
  | nil => exact h
  | cons x p IH =>
    cases h with
    | cons _ _ a b c m k => exact PickTotals.cons x _ a b c m (IH k)
  | swap x y rs =>
    cases h with
    | cons _ _ a b c m k =>
      cases k with
      | cons _ _ _ d _ n tail =>
        have eq:plus (plus a b) d=plus (plus a d) b:=by rw [plus_assoc,plus_assoc,plus_comm b d]
        exact PickTotals.cons x (y::rs) a d c n (PickTotals.cons y rs (plus a d) b c m (eq ▸ tail))
  | trans p q IH J => exact J (IH h)

end Binary57.NineOneAggregate
