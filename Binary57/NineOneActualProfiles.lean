import Binary57.NineOneOutsideChart
import Binary57.NineOneProfileCoverage
import Binary57.NineOneGapArithmetic
namespace Binary57.NineOneAggregate
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open Chart.OneProjection Chart.OneProjection.AffineOmega
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def oddTotal (h:F→Word 2→Fin 5):ℕ :=
  ∑ b:F,∑ r:Word 2,(h b r).val%2

theorem odd_le {C:BinaryCode 57} {D:Chart C 6 2} {M:OneProjection D}
    (S:OutsideChart M) (w:Fin 16):
    oddTotal (S.h w)≤mass S.t w.val := by
  rw [←S.sum w,oddTotal,sum_bit]
  exact Nat.add_le_add (Finset.sum_le_sum (fun _ _=>Nat.mod_le _ _))
    (Finset.sum_le_sum (fun _ _=>Nat.mod_le _ _))

def fibreEquiv : Word 3 ≃ F × Word 2 where
  toFun u:=(u 0,![u 1,u 2])
  invFun u:=![u.1,u.2 0,u.2 1]
  left_inv:=by decide
  right_inv:=by decide

theorem odd_as_mass {C:BinaryCode 57} {D:Chart C 6 2} {M:OneProjection D}
    (S:OutsideChart M) (w:Fin 16) (f:Word 3→F)
    (he:∀ u:Word 3,heightParity (D.word (M.e (bits2 (u 0) 1,S.A.eval (bits4 w))) ![u 1,u 2]).val=f u):
    oddTotal (S.h w)=CodeArithmetic.mass f := by
  unfold oddTotal CodeArithmetic.mass
  have v (u:Word 3):(f u).val=(S.h w (u 0) ![u 1,u 2]).val%2 := by
    rw [←he]
    change (((D.ht (M.e (bits2 (u 0) 1,S.A.eval (bits4 w))) ![u 1,u 2]:ℤ):F)).val=_
    rw [←S.heights,Int.cast_natCast,ZMod.val_natCast]
  have e:= Fintype.sum_equiv fibreEquiv (fun u:Word 3=>(f u).val)
    (fun p:F×Word 2=>(S.h w p.1 p.2).val%2) v
  rw [Fintype.sum_prod_type] at e
  exact e.symm

theorem sorted_all (rows:List Row) (T:Row→Bool)
    (h:∀ r∈rows,T r=true): (sortRows rows).all T=true :=
  List.all_eq_true.mpr (fun r hr=>h r ((sortRows_perm rows).mem_iff.mp hr))

theorem sorted_map_all {α:Type} (xs:List α) (R:α→Row) (T:Row→Bool)
    (h:∀ w∈xs,T (R w)=true):(sortRows (xs.map R)).all T=true := by
  apply sorted_all
  intro r hr
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hr
  exact h w hw

theorem possible_feasible (t:Fin 2) (alpha d:ℕ) (isZero:Bool) (f:ℕ→List ℕ)
    (C:∀ w<16,(if (mass t w / 2+alpha)%2=1 then [2] else if d=1 then [0,4] else [0]).any
      (fun a=>decide (a≤mass t w))=true) :
    feasible (addProfile t alpha d isZero f)=true := by
  unfold feasible
  rw [addProfile_rows]
  refine sorted_map_all coord _ _ (fun w hw=>?_ )
  exact C w (List.mem_range.mp hw)

theorem any_gap (d v alpha a b:ℕ) (d12:d=1 ∨ d=2) (sum:a+b=v)
    (half:a%2=alpha) (other:b%2=alpha) (bound:a-b+(b-a)≤6-2*d) :
    (if (v/2+alpha)%2=1 then [2] else if d=1 then [0,4] else [0]).any
      (fun z=>decide (z≤v))=true := by
  by_cases ord:b≤a
  · exact gap_possible d v alpha d12 a b sum ord half other (Nat.le_trans (Nat.le_add_right _ _) bound)
  · exact gap_possible d v alpha d12 b a ((Nat.add_comm _ _).trans sum) (by omega)
      other half (Nat.le_trans (Nat.le_add_left _ _) bound)

theorem profile_feasible {C:BinaryCode 57} {D:Chart C 6 2} {M:OneProjection D}
    (S:OutsideChart M) (isZero:Bool) (f:ℕ→List ℕ):
    feasible (addProfile S.t S.alpha.val S.d isZero f)=true := by
  apply possible_feasible
  intro w hw
  let a:Fin 16:=⟨w,hw⟩
  exact any_gap S.d (mass S.t w) S.alpha.val
    (halfSum (S.h a) 0) (halfSum (S.h a) 1)
    S.d12 (S.sum a) (S.parity a 0) (S.parity a 1) (S.gapBound a)

end Binary57.NineOneAggregate
