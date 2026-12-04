import Binary57.NineOneActualProfiles
import Binary57.NineOneHeightOptions
namespace Binary57.NineOneAggregate.OutsideChart
open Binary57.NineOneAggregate
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open Chart.OneProjection
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def numHeight (h:F→Word 2→Fin 5) (n:ℕ):ℕ :=
  ∑ b:F,∑ r:Word 2,if (h b r).val=n then 1 else 0

def sumSquare (h:F→Word 2→Fin 5):ℕ :=
  ∑ b:F,∑ r:Word 2,(h b r).val*(h b r).val

variable {C:BinaryCode 57} {D:Chart C 6 2} {M:OneProjection D} (S:OutsideChart M)

def actualTotals (w:Fin 16):Totals :=
  let h:=S.h w
  let o:=oddTotal h
  let q0:=q w.val
  ⟨o*(1-q0),o*q0,numHeight h 3*q0,numHeight h 3*(1-q0),numHeight h 4,
    sumSquare h,if halfGap h=4 then 1 else 0⟩

def rowAt (isZero:Bool) (f:ℕ→List ℕ) (w:ℕ):Row :=
  profileRow S.t S.alpha.val S.d isZero f w

theorem actual_option (isZero:Bool) (f:ℕ→List ℕ) (w:Fin 16)
    (ho:oddTotal (S.h w)∈f w.val) (hz:isZero=true→ oddTotal (S.h w)%4=0) :
    S.actualTotals w∈options (S.rowAt isZero f w.val) := by
  let b:F:=if halfSum (S.h w) 1≤halfSum (S.h w) 0 then 0 else 1
  have ord:halfSum (S.h w) (b+1)≤halfSum (S.h w) b := by
    unfold b
    split <;> rename_i h
    · simpa only [zero_add] using h
    · rw [show (1:F)+1=0 by decide]; omega
  have sum:halfSum (S.h w) b+halfSum (S.h w) (b+1)=mass S.t w.val := by
    rcases Binary60.Low.bitCases b with h|h
    · simpa only [h,zero_add] using S.sum w
    · simpa only [h,show (1:F)+1=0 by decide,add_comm] using S.sum w
  have gap:halfSum (S.h w) b-halfSum (S.h w) (b+1)=halfGap (S.h w):=by
    unfold halfGap
    rcases Binary60.Low.bitCases b with h|h
    · rw [h,zero_add] at ord ⊢; omega
    · rw [h,show (1:F)+1=0 by decide] at ord ⊢; omega
  have adm:=gap_admissible S.d (mass S.t w.val) _ _ S.alpha.val S.d12 sum ord
    (S.parity w b) (S.parity w (b+1)) (gap.symm ▸ S.gapBound w)
  have shape := heights_option (S.rowAt isZero f w.val) _ _ sum ord adm
    (S.h w b) (S.h w (b+1)) rfl rfl (S.bound w b) (S.bound w (b+1))
  dsimp only [rowAt,profileRow] at shape
  have eq (g:F→ℕ):g b+g (b+1)=∑ u:F,g u := by
    rw [sum_bit]
    rcases Binary60.Low.bitCases b with h|h
    · rw [h,zero_add]
    · rw [h,show (1:F)+1=0 by decide,add_comm]
  have e0:=eq (fun k=>∑ r:Word 2,(S.h w k r).val%2)
  have ec (i:ℕ):((∑ r:Word 2,if (S.h w b r).val=i then 1 else 0)+
      ∑ r:Word 2,if (S.h w (b+1) r).val=i then 1 else 0)=numHeight (S.h w) i:=
    eq (fun k=>∑ r:Word 2,if (S.h w k r).val=i then 1 else 0)
  have es:=eq (fun k=>∑ r:Word 2,(S.h w k r).val*(S.h w k r).val)
  change _+_=oddTotal (S.h w) at e0
  change _+_=sumSquare (S.h w) at es
  simp only [gap,e0,ec,es] at shape
  exact shape ho hz

theorem pick_map {X:Type*} (L:List X) (r:X→Row) (f:X→Totals)
    (well:∀ x∈L,f x∈options (r x)) (a:Totals):
    PickTotals (L.map r) a (L.foldl (fun d x=>plus d (f x)) a) := by
  induction L generalizing a with
  | nil => exact PickTotals.nil a
  | cons x xs IH =>
    exact PickTotals.cons (r x) (xs.map r) a (f x) _
      (well x (List.mem_cons_self ..)) (IH (fun z hz=>well z (List.mem_cons_of_mem _ hz)) _)

def sumTotals (L:List Totals):Totals :=
  ⟨(L.map Totals.singOdd).sum,(L.map Totals.otherOdd).sum,(L.map Totals.otherThree).sum,
    (L.map Totals.singThree).sum,(L.map Totals.fours).sum,(L.map Totals.square).sum,(L.map Totals.gap4).sum⟩

theorem foldTotals (L:List Totals) (a:Totals):
    L.foldl plus a = plus a (sumTotals L) := by
  induction L generalizing a with
  | nil => cases a; simp [sumTotals,plus]
  | cons x tail IH =>
    rw [List.foldl_cons,IH,plus_assoc]
    congr 1

def outsideTotals : Totals:=sumTotals (List.ofFn S.actualTotals)

theorem actual_pick (isZero:Bool) (f:ℕ→List ℕ)
    (well:∀ w:Fin 16,oddTotal (S.h w)∈f w.val ∧ (isZero=true→ oddTotal (S.h w)%4=0)) :
    PickTotals (addProfile S.t S.alpha.val S.d isZero f).2.2 empty S.outsideTotals := by
  let r:=S.rowAt isZero f
  let g (w:Fin 16):Row:=r w.val
  have h:=pick_map (List.finRange 16) g S.actualTotals
    (fun w _=>S.actual_option isZero f w (well w).1 (well w).2) empty
  have rows:((List.finRange 16).map g)=coord.map r:=by
    unfold g coord
    rw [←show (List.finRange 16).map Fin.val=List.range 16 by decide,List.map_map]
    rfl
  have tail:(List.finRange 16).foldl (fun d w=>plus d (S.actualTotals w)) empty=S.outsideTotals:=by
    rw [←List.foldl_map,foldTotals,show ∀ a,plus empty a=a from by intro a; cases a; simp [empty,plus]]
    unfold outsideTotals
    congr 1
  rw [rows,tail] at h
  rw [addProfile_rows]
  exact h.perm (sortRows_perm _).symm

theorem outside_expansion :
    let x:=S.outsideTotals
    x.singOdd=∑ w:Fin 16,oddTotal (S.h w)*(1-q w.val) ∧
    x.otherOdd=∑ w:Fin 16,oddTotal (S.h w)*q w.val ∧
    x.otherThree=∑ w:Fin 16,numHeight (S.h w) 3*q w.val ∧
    x.singThree=∑ w:Fin 16,numHeight (S.h w) 3*(1-q w.val) ∧
    x.fours=∑ w:Fin 16,numHeight (S.h w) 4 ∧
    x.square=∑ w:Fin 16,sumSquare (S.h w) ∧
    x.gap4=(Finset.univ.filter (fun w:Fin 16=>halfGap (S.h w)=4)).card := by
  simp only [outsideTotals,sumTotals,List.map_ofFn,List.sum_ofFn,Function.comp_apply,actualTotals,Finset.card_filter,and_self]

end Binary57.NineOneAggregate.OutsideChart

namespace Binary57.NineOneAggregate
export OutsideChart (numHeight sumSquare outsideTotals)
end Binary57.NineOneAggregate
