import Binary57.NineOneModeSound
namespace Binary57.NineOneModes
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def fromCounts (A:List ℕ) (side:ℕ) (x:ℕ→ℕ) : ℕ→Count→Count
  | 0,S=>S
  | t+1,S=>fromCounts A side x t (addPair side (t+2) (x (t+2)) (A[t+2]!-x (t+2)) S)

def dominated (a b:Count):Prop:=
  a.row.products≤b.row.products ∧ a.row.cubic≤b.row.cubic ∧ a.ones≤b.ones ∧
    a.bothOdd≤b.bothOdd ∧ a.zeros≤b.zeros

theorem dominated_refl (a:Count):dominated a a:=⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
theorem dominated_trans {a b c:Count} (h:dominated a b) (j:dominated b c):dominated a c :=
  ⟨h.1.trans j.1,h.2.1.trans j.2.1,h.2.2.1.trans j.2.2.1,
    h.2.2.2.1.trans j.2.2.2.1,h.2.2.2.2.trans j.2.2.2.2⟩

theorem add_dominates (side k x y:ℕ) (S:Count):dominated S (addPair side k x y S) := by
  unfold dominated addPair
  dsimp only
  exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _,
    Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem from_dominates (A:List ℕ) (side:ℕ) (x:ℕ→ℕ) (t:ℕ) (S:Count):
    dominated S (fromCounts A side x t S) := by
  induction t generalizing S with
  | zero => exact dominated_refl S
  | succ t IH =>
    exact dominated_trans (add_dominates side (t+2) (x (t+2)) _ _) (IH _)

def concluded (S:Count) (side a00 a01 a11:ℕ):Row :=
  let w:ℤ:=5-(side:ℤ)
  ⟨S.row.products,S.row.cubic,S.row.moment2+a00*kr2 w+a01*kr2 (w+1)+a11*kr2 (w+2),
    S.row.moment3+a00*kr3 w+a01*kr3 (w+1)+a11*kr3 (w+2)⟩

 

theorem reach_counts (A:List ℕ) (side b cap:ℕ) (x:ℕ→ℕ) (t:ℕ) (S:Count)
    (le:∀ k,2≤k→k≤t+1→x k≤A[k]!)
    (a00 a01 a11:ℕ)
    (prod:(fromCounts A side x t S).row.products≤32)
    (cube:(fromCounts A side x t S).row.cubic≤cap)
    (both:(fromCounts A side x t S).bothOdd+a11=b)
    (one:(fromCounts A side x t S).ones+2*a11+a01=A[1]!)
    (zero:(fromCounts A side x t S).zeros+a01+2*a00=A[0]!) :
    Reach A b side cap S t (concluded (fromCounts A side x t S) side a00 a01 a11) := by
  induction t generalizing S with
  | zero =>
    simp only [fromCounts] at *
    have b1:b-S.bothOdd=a11:=by omega
    have b2:A[1]!-S.ones-2*a11=a01:=by omega
    have b3:A[0]!-S.zeros-a01=2*a00:=by omega
    apply Reach.final
    · omega
    · rw [b1]; omega
    · rw [b1,b2]; omega
    · rw [b1,b2,b3]; omega
    · unfold concluded
      rw [b1,b2,b3,show 2*a00/2=a00 by omega]
      congr <;> ring
  | succ t IH =>
    simp only [fromCounts] at prod cube both one zero ⊢
    let T:=addPair side (t+2) (x (t+2)) (A[t+2]!-x (t+2)) S
    have dom:=from_dominates A side x t T
    have e:(fromCounts A side x t T).bothOdd+a11=b:=both
    have j:(fromCounts A side x t T).ones+2*a11+a01=A[1]!:=one
    have m:(fromCounts A side x t T).zeros+a01+2*a00=A[0]!:=zero
    refine Reach.more (le (t+2) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact dom.2.2.2.1.trans (by omega)
    · exact dom.1.trans prod
    · exact dom.2.1.trans cube
    · exact dom.2.2.1.trans (by omega)
    · exact dom.2.2.2.2.trans (by omega)
    · exact IH T (fun k h j=>le k h (by omega)) prod cube both one zero

end Binary57.NineOneModes
