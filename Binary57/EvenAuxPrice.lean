import Binary57.JointLocalOrder
namespace Binary57.LocalPrices.EvenAux
open JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000

def minPair (t:Quad) (j:Fin 3):ℕ:=
  t.groupMin j

def joint (v:ℕ) (t:Quad):ℕ:=
  (List.ofFn (fun j:Fin 3=>minPair t j*(v-minPair t j))).sum

def matchParity (t:Quad) (i:Fin 3) : ℕ := (minPair t i)%2

def admissible (v q odd:ℕ) (t:Quad):Bool :=
  let largest:=t.last
  decide (t.sum=v ∧ 9*largest≤22+4*q+2*v ∧ (q=1 ∧ 3≤v→t.first=0) ∧
    (List.ofFn fun i:Fin 3=>matchParity t i).count 1=odd)

def lower (v q odd:ℕ):ℕ :=
  (cuts.filter fun t=>admissible v q odd t).foldl (fun best t=>min best (joint v t)) 1000

theorem fold_min_le {X:Type*} (f:X→ℕ) (L:List X) (k:ℕ) (x:X) (m:x∈L):
    L.foldl (fun best y=>min best (f y)) k≤f x := by
  have le (L:List X) (k:ℕ):L.foldl (fun best y=>min best (f y)) k≤k:=by
    induction L generalizing k with
    | nil => rfl
    | cons r s IH => exact (IH _).trans (min_le_left _ _)
  induction L generalizing k with
  | nil => nomatch m
  | cons y L IH =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp m with rfl|m
    · exact (le _ _).trans (min_le_right _ _)
    · exact IH _ m

theorem maybe_cost (v q odd:ℕ) (t:Quad) (mt:t∈cuts) (ok:admissible v q odd t=true):
    lower v q odd≤joint v t :=
  fold_min_le _ _ _ _ (List.mem_filter.mpr ⟨mt,ok⟩)

def evalLow (v q odd:ℕ):ℕ :=
  if v=0 then (if odd=0 then 0 else 1000) else
  if v=2 then odd else
  if v=4 then 8-odd else
  if odd=2 then 18 else if q=0 then 24 else 16

theorem lower_table : ∀ (v:Fin 7) (q odd:Fin 2),v.val%2=0→
    lower v.val q.val (2*odd.val)=evalLow v.val q.val (2*odd.val) :=by decide +kernel

theorem bound_from_table (v q odd:ℕ) (v6:v≤6) (ev:v%2=0) (ql:q≤1)
    (par:odd=0 ∨ odd=2) (t:Quad) (mt:t∈cuts) (ok:admissible v q odd t=true) :
    evalLow v q odd≤joint v t := by
  have w:odd/2<2:=by omega
  have eq:=lower_table ⟨v,by omega⟩ ⟨q,by omega⟩ ⟨odd/2,w⟩ ev
  change lower v q (2*(odd/2))=evalLow v q (2*(odd/2)) at eq
  rw [show 2*(odd/2)=odd by omega] at eq
  rw [←eq]
  exact maybe_cost _ _ _ _ mt ok

theorem joint_min_filter (v:ℕ) (J:Fin 3→ℕ) (t:Quad)
    (matching:∃ e:Fin 3≃Fin 3,∀ g,min (J g) (v-J g)=minPair t (e g))
    (cap:∀ g,J g≤v) :
    joint v t=∑ g:Fin 3,J g*(v-J g) := by
  obtain ⟨e,law⟩:=matching
  rw [joint,List.sum_ofFn]
  symm
  apply Fintype.sum_equiv e
  intro g
  rw [←law]
  rcases le_total (J g) (v-J g) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,Nat.sub_sub_self (cap g),Nat.mul_comm]

theorem parity_min (v j:ℕ) (h:j≤v) (even:2∣v):min j (v-j)%2=j%2 := by
  rcases le_total j (v-j) with w|w
  · rw [min_eq_left w]
  · rw [min_eq_right w]
    omega

end Binary57.LocalPrices.EvenAux
