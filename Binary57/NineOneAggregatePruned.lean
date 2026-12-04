import Binary57.NineOneAggregateSound
namespace Binary57.NineOneAggregate
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def gapCap (d:ℕ):ℕ:=if d=1 then 2 else 0
def within (d:ℕ) (t:Totals):Prop:=t.fours=0 ∧ t.square≤152 ∧ t.gap4≤gapCap d
instance (d:ℕ) (t:Totals):Decidable (within d t):=by unfold within; infer_instance

 

def appendPruned (d:ℕ) (L:List Totals) (r:Row):List Totals :=
  dedup (L.flatMap (fun a=>(options r).filterMap (fun b=>
    if within d (plus a b) then some (plus a b) else none)))

def prunedStates (d:ℕ) (rows:List Row):List Totals :=
  rows.foldl (appendPruned d) [empty]

theorem PickTotals.prefix {rs a c} (h:PickTotals rs a c) :
    a.fours≤c.fours ∧ a.square≤c.square ∧ a.gap4≤c.gap4 := by
  induction h with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | cons r rs a b c hr rest IH =>
    exact ⟨(Nat.le_add_right _ _).trans IH.1,(Nat.le_add_right _ _).trans IH.2.1,
      (Nat.le_add_right _ _).trans IH.2.2⟩

theorem PickTotals.completePruned {rs a c} (h:PickTotals rs a c) (d:ℕ) (cap:within d c)
    (L:List Totals) (hL:a∈L) : c∈rs.foldl (appendPruned d) L := by
  induction h generalizing L with
  | nil => exact hL
  | cons r rs a b c hr rest IH =>
    apply IH cap
    have bounds:=rest.prefix
    have c0:=cap.1
    have u:within d (plus a b):=⟨by omega,bounds.2.1.trans cap.2.1,bounds.2.2.trans cap.2.2⟩
    unfold appendPruned
    apply dedup_complete
    apply List.mem_flatMap.mpr
    refine ⟨a,hL,?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨b,hr,if_pos u⟩

theorem distribution_limits (period:Bool) (d E:ℕ) (x:Totals) (A:List ℕ)
    (ok:distribution period d E x=some A):within d x:=by
  unfold distribution at ok
  dsimp only at ok
  by_cases e:period=true ∧ (3+(x.singOdd:ℤ))+(4+(x.otherOdd:ℤ))+1>32
  · simp only [if_pos e,reduceCtorEq] at ok
  · rw [if_neg e] at ok
    have b:¬(x.gap4≠(if d=1 then 2 else 0) ∨ x.fours≠0 ∨ x.square+71+8*E≠223):=by
      intro a
      simp only [if_pos a,reduceCtorEq] at ok
    push Not at b
    exact ⟨b.2.1,by omega,b.1.le⟩

def checkedSpectrum (p:Bool × ℕ × List Row):List (List ℕ) :=
  (prunedStates p.2.1 p.2.2).flatMap (fun x=>
    (List.range 5).filterMap (fun e=>distribution p.1 p.2.1 e x))

theorem checkedSpectrum_complete (p:Bool × ℕ × List Row) (x:Totals) (E:ℕ) (he:E<5)
    (h:PickTotals p.2.2 empty x) (A:List ℕ) (ok:distribution p.1 p.2.1 E x=some A):
    A∈checkedSpectrum p := by
  have W:=h.completePruned p.2.1 (distribution_limits p.1 p.2.1 E x A ok) [empty] (by simp)
  exact List.mem_flatMap.mpr ⟨x,W,List.mem_filterMap.mpr ⟨E,List.mem_range.mpr he,ok⟩⟩

end Binary57.NineOneAggregate
