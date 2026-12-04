import Binary57.NineOneModes
namespace Binary57.NineOneModes
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

 
inductive Reach (A:List ℕ) (b side cap:ℕ) : Count → ℕ → Row → Prop
  | final {S row} (m:S.bothOdd≤b)
      (h:S.ones+2*(b-S.bothOdd)≤A[1]!)
      (j:S.zeros+(A[1]!-S.ones-2*(b-S.bothOdd))≤A[0]!)
      (z:(A[0]!-S.zeros-(A[1]!-S.ones-2*(b-S.bothOdd)))%2=0)
      (law:row=⟨S.row.products,S.row.cubic,
        S.row.moment2+((A[0]!-S.zeros-(A[1]!-S.ones-2*(b-S.bothOdd)))/2:ℕ)*kr2 (5-side)+
          ((A[1]!-S.ones-2*(b-S.bothOdd):ℕ):ℤ)*kr2 (6-side)+((b-S.bothOdd:ℕ):ℤ)*kr2 (7-side),
        S.row.moment3+((A[0]!-S.zeros-(A[1]!-S.ones-2*(b-S.bothOdd)))/2:ℕ)*kr3 (5-side)+
          ((A[1]!-S.ones-2*(b-S.bothOdd):ℕ):ℤ)*kr3 (6-side)+((b-S.bothOdd:ℕ):ℤ)*kr3 (7-side)⟩) :
      Reach A b side cap S 0 row
  | more {S t row x} (le:x≤A[t+2]!)
      (m:(addPair side (t+2) x (A[t+2]!-x) S).bothOdd≤b)
      (p:(addPair side (t+2) x (A[t+2]!-x) S).row.products≤32)
      (c:(addPair side (t+2) x (A[t+2]!-x) S).row.cubic≤cap)
      (o:(addPair side (t+2) x (A[t+2]!-x) S).ones≤A[1]!)
      (z:(addPair side (t+2) x (A[t+2]!-x) S).zeros≤A[0]!)
      (next:Reach A b side cap (addPair side (t+2) x (A[t+2]!-x) S) t row) :
      Reach A b side cap S (t+1) row

theorem Reach.complete {A b side cap S t row} (h:Reach A b side cap S t row):
    row∈rowsFrom A b side cap S t := by
  induction h with
  | @final S row m n p z law =>
    rw [rowsFrom,finish,if_pos ⟨m,n,p,z⟩,List.mem_singleton,law]
    congr <;> ring
  | @more S t row x le m p c o z next IH =>
    simp only [rowsFrom]
    apply List.mem_flatMap.mpr
    refine ⟨x,?_,?_⟩
    · apply List.mem_range.mpr
      have p':S.row.products+((t+2)/2)*x≤32:=p
      have c':S.row.cubic+(t+2)*(t+2-1)*x≤cap:=c
      have a:0<(t+2)/2:=by omega
      have b:0<(t+2)*(t+2-1):=by exact Nat.mul_pos (by omega) (by omega)
      have gl:x≤(32-S.row.products)/((t+2)/2):= (Nat.le_div_iff_mul_le a).mpr
        (by rw [mul_comm]; omega)
      have gc:x≤(cap-S.row.cubic)/((t+2)*(t+2-1)):=(Nat.le_div_iff_mul_le b).mpr
        (by rw [mul_comm]; omega)
      exact Nat.lt_succ_of_le (le_min le (le_min gl gc))
    · rw [if_pos ⟨m,p,c,o,z⟩]
      exact IH

theorem excludes_checked {A:List ℕ} (ok:checked A=true) (p q:Row)
    (I:Reach (insideHist A[8]!) 16 0 (limit A) empty 7 p)
    (O:Reach (outsideHist A) 8 1 (limit A) empty 7 q)
    (sum:p.products+q.products=32) (pass:passes p q (limit A)=true) : False := by
  have a:p∈rows (insideHist A[8]!) 16 0 (limit A):=I.complete
  have b:q∈rows (outsideHist A) 8 1 (limit A):=O.complete
  have d:p.products<33:=by omega
  unfold checked at ok
  have i:=List.all_eq_true.mp ok p.products (List.mem_range.mpr d)
  have h:=List.all_eq_true.mp i p (List.mem_filter.mpr ⟨a,by simp⟩)
  have h':q.products=32-p.products:=by omega
  have j:=List.all_eq_true.mp h q (List.mem_filter.mpr ⟨b,by simp [h']⟩)
  simp [pass] at j
end Binary57.NineOneModes
