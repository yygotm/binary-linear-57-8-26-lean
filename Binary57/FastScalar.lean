import Binary57.ScalarOptions
namespace Binary57.LocalPrices
open scoped BigOperators
set_option maxRecDepth 16384

 
def scalarCheck {n k:ℕ} (t:Table n k) (rows:Fin n→ScalarRow)
    (origin:ℤ) (ch:Fin k→Fin n→ℤ) (h:ℤ) : Bool :=
  decide (0<t.denominator) &&
  (List.finRange n).all (fun i=>
    let r:=rows i
    let coef:=(List.ofFn (fun p=>t.slope p*ch p i)).sum
    decide (r.height≤8) &&
      (List.finRange 9).all (fun j=>if r.admits j.val then
        decide (t.price i≤t.denominator*r.cost j.val+coef*r.signal j.val)
        else true)) &&
  decide (t.denominator*h≤
    (List.ofFn (fun p=>origin*t.slope p-64*max (t.slope p) 0)).sum+(List.ofFn t.price).sum)

theorem scalar_check_sound {n k:ℕ} (t:Table n k) (rows:Fin n→ScalarRow)
    (origin:ℤ) (ch:Fin k→Fin n→ℤ) (h:ℤ) (ok:scalarCheck t rows origin ch h=true) :
    scalarOK t rows origin ch h := by
  unfold scalarCheck at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies,
    List.sum_ofFn] at ok
  refine ⟨ok.1.1,fun i=>(ok.1.2 i).1,fun i j j_ok=>?_,ok.2⟩
  have h:=(ok.1.2 i).2 j
  rw [if_pos j_ok] at h
  exact of_decide_eq_true h
end Binary57.LocalPrices
