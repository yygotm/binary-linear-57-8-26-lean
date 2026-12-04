import Binary57.FramePeaks
namespace Binary57.PeakGraph
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
abbrev Edge := Fin 10
def ends (e : Edge) : Finset (Fin 5) := (![{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}] : Fin 10 → Finset (Fin 5)) e
 
def inside (e t : Edge) : Bool := decide (Disjoint (ends e) (ends t))
def vertex (v : Fin 5) (e : Edge) : Nat := if v∈ends e then 1 else 0

theorem edge_labels : ∀ s : Finset (Fin 5),s.card=2 → ∃ e,ends e=s := by decide
theorem triangle_labels : ∀ s : Finset (Fin 5),s.card=3 → ∃ t,(ends t)ᶜ=s := by decide
theorem endpoints : ∀ e,∃ a b : Fin 5,a≠b ∧ ends e={a,b} := by decide
theorem edge_inside : ∀ e t,inside e t=true ↔ ends e⊆(ends t)ᶜ := by decide
theorem incidence : ∀ t : Edge,(∑ e : Edge,if inside e t then 1 else 0)= (3:ℕ) := by decide
theorem even_incidence : ∀ t : Edge,∀ v : Fin 5,2∣∑ e : Edge,(if inside e t then 1 else 0)*vertex v e := by decide
theorem vertex_deg : ∀ v : Fin 5,(∑ e : Edge,vertex v e)=4 := by decide

 

theorem three_zeros : ∀ a b c : Edge,a≠b → a≠c → b≠c →
    (∀ v : Fin 5,2∣vertex v a+vertex v b+vertex v c) →
    ∃ e : Edge,∀ t : Edge,inside a t=false → inside b t=false → inside c t=false → inside e t=true := by
  decide +kernel

theorem graph_impossible {X : Type*} [Fintype X] (seven : Fintype.card X=7) (T : X → Edge)
    (bounded : ∀ e : Edge,let n := (Finset.univ.filter (fun x => inside e (T x))).card
      n=0 ∨ n=1 ∨ n=3) : False := by
  classical
  let N (e : Edge) := (Finset.univ.filter (fun x => inside e (T x))).card
  let Z := Finset.univ.filter (fun e : Edge => N e=0)
  let H := Finset.univ.filter (fun e : Edge => N e=3)
  have sum : (∑ e,N e)=21 := by
    simp only [N,Finset.card_filter,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (e : Edge) (x : X) => if inside e (T x) then (1:Nat) else 0),incidence]
    simp [seven]
  have parity (v : Fin 5) : 2∣∑ e : Edge,N e*vertex v e := by
    simp only [N,Finset.card_filter,Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.dvd_sum (fun x _ => even_incidence (T x) v)
  have parts (e : Edge) : N e+(if N e=0 then 1 else 0)=1+2*(if N e=3 then 1 else 0) := by
    rcases bounded e with h|h|h <;> change N e=_ at h <;> simp [h]
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun e _ => parts e)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,sum,←Finset.card_filter,←Finset.card_filter] at total
  change 21+Z.card=_+2*H.card at total
  have dis : Disjoint Z H := Finset.disjoint_left.mpr (fun x hz hh => by
    have a := (Finset.mem_filter.mp hz).2; have b := (Finset.mem_filter.mp hh).2; omega)
  have cap := Finset.card_le_univ (Z∪H); rw [Finset.card_union_of_disjoint dis,Fintype.card_fin] at cap
  have ten : (∑ _ : Edge,(1:Nat))=10 := by decide
  rw [ten] at total
  have zp (v : Fin 5) : 2∣∑ e∈Z,vertex v e := by
    let A := fun e : Edge => (if N e=3 then 1 else 0)*vertex v e
    have row (e : Edge) : N e*vertex v e+(if N e=0 then vertex v e else 0)=vertex v e+2*A e := by
      rcases bounded e with h|h|h <;> change N e=_ at h <;> simp [h,A] <;> omega
    have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun e _ => row e)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.mul_sum,vertex_deg] at s
    change (∑ e,N e*vertex v e)+(∑ e∈Z,vertex v e)=4+2*(∑ e,A e) at s
    have := parity v; omega
  rcases (by omega : Z.card=1 ∨ Z.card=3) with one|three
  · obtain ⟨e,eq⟩ := Finset.card_eq_one.mp one
    obtain ⟨v,hv⟩ := (by decide : ∀ e : Edge,∃ v,vertex v e=1) e
    have := zp v; simp [eq,hv] at this
  · obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp three
    have p (v : Fin 5) := zp v
    simp only [eq,Finset.sum_insert (by simp [ab,ac] : a∉({b,c}:Finset Edge)),
      Finset.sum_insert (by simpa using bc : b∉({c}:Finset Edge)),Finset.sum_singleton,←Nat.add_assoc] at p
    obtain ⟨e,all⟩ := three_zeros a b c ab ac bc p
    have vanish (v) (hv : v∈Z) (x : X) : inside v (T x)=false := by
      have z := Finset.card_eq_zero.mp ((Finset.mem_filter.mp hv).2 : N v=0)
      by_contra h; have m : x∈Finset.univ.filter (fun x => inside v (T x)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.eq_true_of_not_eq_false h⟩
      rw [z] at m; exact Finset.notMem_empty _ m
    have hit (x : X) : inside e (T x)=true := all (T x) (vanish a (by simp [eq]) x)
      (vanish b (by simp [eq]) x) (vanish c (by simp [eq]) x)
    have count : N e=7 := by simp [N,hit,seven]
    have h := bounded e; change N e=0 ∨ N e=1 ∨ N e=3 at h; omega
end Binary57.PeakGraph
