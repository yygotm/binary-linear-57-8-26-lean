import Binary57.NineOneAggregatePruned
import Binary57.JointLocalOrder
namespace Binary57.NineOneAggregate
open BinaryBasics CodeArithmetic LocalPrices.JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def HeightRow := Fin 5 × Fin 5 × Fin 5 × Fin 5

theorem arranged_part (q v a:ℕ) (h:Word 2→Fin 5)
    (sum:(∑ x:Word 2,(h x).val)=a)
    (bound:∀ x:Word 2,8*((h x).val:ℤ)≤20+4*(q:ℤ)+2*(a:ℤ)-(v:ℤ)) :
    ∃ (H:List ℕ), H∈part4 q v a ∧
      (∀ f:ℕ→ℕ,(H.map f).sum=∑ x:Word 2,f (h x).val) := by
  obtain ⟨e,o⟩:=local_order h
  let z:=sortedQuad h e
  have i: (z.1.val+z.2.1.val+z.2.2.1.val+z.2.2.2.val)=a:=by
    have t:=quad_sum h e
    rw [sum] at t
    simpa only [Quad.sum,Quad.parts,List.sum_cons,List.sum_nil,add_zero,←Nat.add_assoc] using t
  have b:8*(z.2.2.2.val:ℤ)≤20+4*(q:ℤ)+2*(a:ℤ)-(v:ℤ):=bound (e 3)
  refine ⟨z.parts,part4_complete o i b,fun f=>?_⟩
  have eq:=Fintype.sum_equiv e (fun i:Fin 4=>f (h (e i)).val) (fun x:Word 2=>f (h x).val) (fun _=>rfl)
  rw [Fin.sum_univ_four] at eq
  simpa only [z,Quad.parts,sortedQuad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,←Nat.add_assoc] using eq

theorem list_count_eq (H:List ℕ) (p:ℕ→Bool):
    (H.filter p).length=(H.map (fun x=>if p x then 1 else 0)).sum := by
  induction H with
  | nil => rfl
  | cons x xs IH =>
    unfold List.filter
    simp only [List.map_cons,List.sum_cons]
    cases b:p x <;> simp only [b,Bool.false_eq_true,ite_false,ite_true,IH,List.length_cons,zero_add] <;> omega

 

theorem heights_option (r:Row) (a b:ℕ) (hsum:a+b=r.v) (ord:b≤a) (delta:a-b∈r.mags)
    (H K:Word 2→Fin 5)
    (ha:(∑ x:Word 2,(H x).val)=a) (hb:(∑ x:Word 2,(K x).val)=b)
    (hi:∀ x:Word 2,8*((H x).val:ℤ)≤20+4*(r.q:ℤ)+2*(a:ℤ)-(r.v:ℤ))
    (ki:∀ x:Word 2,8*((K x).val:ℤ)≤20+4*(r.q:ℤ)+2*(b:ℤ)-(r.v:ℤ)) :
    let n:= (∑ x:Word 2,(H x).val%2)+(∑ x:Word 2,(K x).val%2)
    let t (j:ℕ):ℕ:=(∑ x:Word 2,if (H x).val=j then 1 else 0)+(∑ x:Word 2,if (K x).val=j then 1 else 0)
    let sq:ℕ:=(∑ x:Word 2,(H x).val*(H x).val)+(∑ x:Word 2,(K x).val*(K x).val)
    n∈r.odd→(r.evenRank=true → n%4=0)→
    (⟨n*(1-r.q),n*r.q,t 3*r.q,t 3*(1-r.q),t 4,sq,if a-b=4 then 1 else 0⟩:Totals)∈options r := by
  dsimp only
  intro n d
  obtain ⟨I,ai,h⟩:=arranged_part r.q r.v a H ha hi
  obtain ⟨J,bj,k⟩:=arranged_part r.q r.v b K hb ki
  have o:oddCount (I++J)=(∑ x:Word 2,(H x).val%2)+(∑ x:Word 2,(K x).val%2):=by
    simp only [oddCount,List.map_append,List.sum_append,h,k]
  have c (l:ℕ):(List.filter (·==l) (I++J)).length=
      (∑ x:Word 2,if (H x).val=l then 1 else 0)+(∑ x:Word 2,if (K x).val=l then 1 else 0):=by
    rw [list_count_eq,List.map_append,List.sum_append,h,k]
    simp only [beq_iff_eq]
  have s:square (I++J)=(∑ x:Word 2,(H x).val*(H x).val)+(∑ x:Word 2,(K x).val*(K x).val):=by
    simp only [square,List.map_append,List.sum_append,h,k]
  have m:=option_complete r a b hsum ord delta I J ai bj (o ▸ n) (fun f=>o ▸ d f)
  simpa only [rowTotals,o,count3,count4,c,s] using m

end Binary57.NineOneAggregate
