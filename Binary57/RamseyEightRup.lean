import Binary57.RamseyEightModel
namespace Binary57.RamseyEight.Rup
open Std.Sat
abbrev Lit := Nat × Bool
abbrev Clause := CNF.Clause Nat
abbrev Step := Clause × List Nat

def flip (l : Lit) : Lit := (l.1,!l.2)
def remains (known : List Lit) (c : Clause) := c.filter fun l => !(known.contains (flip l))
def propagate (db : Array Clause) (known : List Lit) : List Nat → Bool
  | [] => false
  | i::tail =>
    match db[i-1]? with
    | none => false
    | some c =>
      match remains known c with
      | [] => true
      | [l] => propagate db (l::known) tail
      | _::_::_ => false

def holds (v : Nat→Bool) (l : Lit) := v l.1=l.2
def satisfied (v : Nat→Bool) (c : Clause) := ∃ l∈c, holds v l

theorem live_of_sat {v dbits c} (known : ∀ l∈dbits,holds v l) (sat : satisfied v c) :
    satisfied v (remains dbits c) := by
  obtain ⟨l,inC,yes⟩:=sat
  refine ⟨l,List.mem_filter.mpr ⟨inC,?_⟩,yes⟩
  have no : flip l ∉ dbits := by
    intro m; have h:=known _ m
    change v l.1 = !l.2 at h
    rw [yes] at h
    exact (by decide : ∀ b:Bool, b ≠ !b) _ h
  simpa [List.contains_iff_mem] using no

theorem propagate_sound (v : Nat→Bool) (db : Array Clause) (all : ∀ c∈db,satisfied v c)
    (known : List Lit) (truth : ∀ l∈known,holds v l) (hints : List Nat) :
    propagate db known hints = false := by
  induction hints generalizing known with
  | nil => rfl
  | cons i tail ih =>
    simp only [propagate]
    split
    · rfl
    next c lookup =>
      have cdb : c∈db := Array.mem_of_getElem? lookup
      have valid := live_of_sat truth (all _ cdb)
      split
      next eq => rw [eq] at valid; simpa [satisfied] using valid
      next l eq =>
        rw [eq] at valid
        have point : holds v l := by simpa [satisfied] using valid
        apply ih
        intro k mk; rcases List.mem_cons.mp mk with rfl|m
        · exact point
        · exact truth k m
      next => rfl

theorem inferred (v : Nat→Bool) (db : Array Clause) (all : ∀ c∈db,satisfied v c)
    (c : Clause) (h : List Nat) (ok : propagate db (c.map flip) h=true) : satisfied v c := by
  by_contra no
  have falsity (l:Lit) (m:l∈c.map flip) : holds v l := by
    obtain ⟨⟨i,b⟩,mem,rfl⟩:=List.mem_map.mp m
    have bad : v i ≠ b := fun yes=>no ⟨(i,b),mem,yes⟩
    change v i = !b
    cases b <;> cases val:v i <;> simp_all
  have contra:=propagate_sound v db all _ falsity h
  simp_all

def check (db : Array Clause) : List Step → Bool
  | [] => false
  | (c,h)::tail => propagate db (c.map flip) h && (c.isEmpty || check (db.push c) tail)

theorem check_sound (v : Nat → Bool) (db : Array Clause) (all : ∀ c∈db,satisfied v c)
    (steps : List Step) : check db steps=false := by
  induction steps generalizing db with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨c,h⟩:=step
    simp only [check]
    cases hp : propagate db (c.map flip) h with
    | false => rfl
    | true =>
      have cs:=inferred v db all c h hp
      have notEmpty : c.isEmpty=false := by cases c <;> simp_all [satisfied]
      rw [notEmpty,ih _ (fun x m=>by
        rcases Array.mem_push.mp m with inDb|eq
        · exact all _ inDb
        · simpa [eq] using cs)]
      rfl

theorem unsat (f : CNF Nat) (steps : List Step) (ok : check f.clauses steps=true) : f.Unsat := by
  intro v
  cases eq:f.eval v with
  | false => rfl
  | true =>
    have all (c) (m:c∈f.clauses) : satisfied v c := by
      obtain ⟨i,hi,rfl⟩:=Array.getElem_of_mem m
      have t := (Array.all_eq_true.mp eq) i hi
      simpa [CNF.Clause.eval,List.any_eq_true,satisfied,holds] using t
    exact False.elim (Bool.noConfusion (ok.symm.trans (check_sound v _ all steps)))
end Binary57.RamseyEight.Rup
