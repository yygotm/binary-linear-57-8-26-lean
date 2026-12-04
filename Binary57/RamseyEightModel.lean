import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import Std.Tactic.BVDecide.LRAT.Checker
namespace Binary57.RamseyEight
open Std.Sat
abbrev V := Fin 8
abbrev Rel := V → V → Bool

 
inductive Pattern where
  | triangle (a b c : V)
  | square (a b c d : V)
  | independent (a b c d : V)
  deriving DecidableEq, Repr
namespace Pattern
def vertices : Pattern → List V
  | .triangle a b c => [a,b,c]
  | .square a b c d | .independent a b c d => [a,b,c,d]
def edges : Pattern → List (V × V)
  | .triangle a b c => [(a,b),(a,c),(b,c)]
  | .square a b c d => [(a,b),(b,c),(c,d),(d,a)]
  | .independent a b c d => [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)]
def sign : Pattern → Bool
  | .independent .. => true
  | _ => false
def holds (r : Pattern) (g : Rel) : Prop := ∃ e ∈ r.edges, g e.1 e.2 = r.sign
end Pattern

def edgeId (i j : V) := 8 * min i.val j.val + max i.val j.val
def clause (r : Pattern) : CNF.Clause Nat := r.edges.map fun (i,j) => (edgeId i j,r.sign)
def pins (d : V) : List (CNF.Clause Nat) := (List.finRange 7).map fun j =>
  [(edgeId 0 j.succ,decide (j.val<d.val))]
def formula (rows : List Pattern) (d : V) : CNF Nat := ⟨(rows.map clause ++ pins d).toArray⟩

def decode (g : Rel) (n : Nat) : Bool := g ⟨(n/8)%8,by omega⟩ ⟨n%8,by omega⟩
theorem decode_pair (g : Rel) (symm : ∀ i j,g i j=g j i) (i j:V) :
    decode g (edgeId i j)=g i j := by
  have h : ((edgeId i j / 8) % 8 = (min i j).val ∧ edgeId i j % 8 = (max i j).val) :=
    (by decide : ∀ a b:V,(edgeId a b / 8) % 8 = (min a b).val ∧ edgeId a b % 8 = (max a b).val) i j
  unfold decode
  rw [show (⟨(edgeId i j/8)%8,by omega⟩:V)=min i j from Fin.ext h.1,
      show (⟨edgeId i j%8,by omega⟩:V)=max i j from Fin.ext h.2]
  rcases le_total i j with a|a
  · rw [min_eq_left a,max_eq_right a]
  · rw [min_eq_right a,max_eq_left a,symm]

theorem satisfies (rows : List Pattern) (d : V) (g : Rel) (symm : ∀ i j,g i j=g j i)
    (patterns : ∀ r∈rows,r.holds g) (deg : ∀ j:Fin 7,g 0 j.succ=decide (j.val<d.val)) :
    (formula rows d).eval (decode g)=true := by
  change ((rows.map clause ++ pins d).toArray.all _) = true
  rw [List.all_toArray]
  apply List.all_eq_true.mpr
  intro c member
  have hc := List.mem_append.mp member
  rcases hc with h|h
  · obtain ⟨r,m,rfl⟩:=List.mem_map.mp h
    obtain ⟨⟨i,j⟩,inside,hit⟩:=patterns r m
    apply List.any_eq_true.mpr
    exact ⟨(edgeId i j,r.sign),List.mem_map.mpr ⟨(i,j),inside,rfl⟩,by simp [decode_pair g symm,hit]⟩
  · obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
    simp [CNF.Clause.eval,decode_pair g symm,deg]

 
def mask (p : Fin 7 → Bool) : Nat := ∑ j : Fin 7, if p j then 2^j.val else 0
def bit (m : Fin 128) (j : Fin 7) := m.val.testBit j.val
def degree (m : Fin 128) : V := ⟨((List.finRange 7).filter (bit m)).length % 8,by omega⟩
def order (m : Fin 128) (i : V) : V :=
  (0 :: (((List.finRange 7).filter (bit m) ++ (List.finRange 7).filter (fun j=> !(bit m j))).map Fin.succ)).getD i.val 0
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
private theorem mask_spec : ∀ p:Fin 7 → Bool,mask p<128 ∧ ∀ j:Fin 7,(mask p).testBit j.val = p j := by decide +kernel
private theorem order_spec : ∀ m : Fin 128, order m 0=0 ∧
    (∀ i j:V, order m i=order m j → i=j) ∧
    ∀ j:Fin 7, ∃ t:Fin 7, order m j.succ=t.succ ∧ bit m t=decide (j.val<(degree m).val) := by decide +kernel

theorem label (g : Rel) : ∃ (f : V → V) (d : V), Function.Injective f ∧
    ∀ j:Fin 7, g (f 0) (f j.succ) = decide (j.val<d.val) := by
  let p (j:Fin 7):=g 0 j.succ
  let m : Fin 128:=⟨mask p,(mask_spec p).1⟩
  obtain ⟨zero,inj,sides⟩:=order_spec m
  refine ⟨order m,degree m, fun _ _=>inj _ _,?_⟩
  intro j; obtain ⟨t,eq,h⟩:=sides j
  rw [zero,eq,←h]; exact ((mask_spec p).2 t).symm
end Binary57.RamseyEight
