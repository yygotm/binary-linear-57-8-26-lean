import Binary57.ThirteenPositiveWeight
import Binary57.ThirteenFortyMeaning
namespace Binary57.EightOdd.FortyChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {C:BinaryCode 57} {D:Chart C 6 2} (H:FortyChart D)

def numericPair (m:Fin 5) (x y:Word 6):F :=
  chartBit m (x+y)+chartBit m x+chartBit m y

def numericTest (m:Fin 5) (O:Finset (Word 6)) (x:Word 6):ℤ:=
  let a:ℤ:=if fixedCheck m x then (if x∈O then 8 else 16) else 12
  2*(modelWeight x:ℤ)-a+8-4*((chartBit m x).val:ℤ)

def numericMark (m:Fin 5) (O:Finset (Word 6)) (x:Word 6):ℤ:=
  if x≠0 ∧ numericTest m O x=8 then 1 else 0

def numericHeight (m:Fin 5) (O:Finset (Word 6)) (x:Word 6):ℤ:=
  (∑ y:Word 6,numericMark m O y * ((numericPair m y x).val:ℤ))-6+2*((chartBit m x).val:ℤ)

theorem numeric_mark (hr:Module.finrank F (radical C)=2)
    (hf:full C) (hi:Function.Injective (column C)) (x:Word 6):
    D.planeMarkMass (H.E x)=numericMark H.m H.positive x := by
  by_cases z:x=0
  · rw [z,map_zero,D.no_origin_mark hr hf,numericMark]
    simp only [ne_eq,eq_self,not_true_eq_false,false_and,ite_false]
  · have eq:=H.positive_mark_eval x z
    dsimp only at eq
    change 8*D.planeMarkMass (H.E x)=numericTest H.m H.positive x at eq
    have one:=D.mark_mass_indicator hi hr (H.E x)
    rw [numericMark]
    simp only [z,true_and,ne_eq,not_false_eq_true]
    by_cases i:H.E x∈(D.group 0).image D.frequency
    · rw [if_pos i] at one
      have n:numericTest H.m H.positive x=8:=by rw [one] at eq; omega
      rw [if_pos n]
      exact one
    · rw [if_neg i] at one
      have n:numericTest H.m H.positive x≠8:=by rw [one] at eq; omega
      rw [if_neg n]
      exact one

private theorem polar_from_eq (f a b p:F) (h:f=a+b+p):p=f+a+b:=
  (by decide : ∀ f a b p:F,f=a+b+p→p=f+a+b) f a b p h

theorem numeric_polar (ev:∀ x:C,2∣wt x.val) (x y:Word 6):
    D.quotientPair (H.E x) (H.E y)=numericPair H.m x y := by
  have e:D.qBase (H.E (x+y))=D.qBase (H.E x)+D.qBase (H.E y)+
      D.quotientPair (H.E x) (H.E y):=by
    rw [map_add]
    exact D.base_add_symm ev _ _
  rw [H.q,H.q,H.q] at e
  exact polar_from_eq _ _ _ _ e

private theorem mark_eval (hr:Module.finrank F (radical C)=2) (z:Word 6) :
    (∑ y:Word 6,D.planeMarkMass y*((D.quotientPair y z).val:ℤ))=D.aConst z := by
  unfold planeMarkMass aConst
  simp only [Finset.sum_mul,Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi=>?_)
  simp only [atom,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have t:i∈selected C:=marked_group D hr ▸ hi
  rw [D.phase_frequency i (Finset.mem_filter.mp t).2]

theorem numeric_height (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=13) (_s:D.markSum=0) (x:Word 6):
    D.layerMass (H.E x)=numericHeight H.m H.positive x := by
  have h:=D.heights_plane hk ev (by omega) (H.E x)
  change 2*D.layerMass (H.E x)=_ at h
  rw [m,H.q] at h
  have u:=mark_eval (D:=D) hr (H.E x)
  rw [←Equiv.sum_comp H.E.toEquiv (fun y=>D.planeMarkMass y*((D.quotientPair y (H.E x)).val:ℤ))] at u
  change (∑ y:Word 6,D.planeMarkMass (H.E y)*((D.quotientPair (H.E y) (H.E x)).val:ℤ))=_ at u
  simp only [H.numeric_mark hr hf hi,H.numeric_polar ev] at u
  unfold numericHeight
  omega

end Binary57.EightOdd.FortyChart
