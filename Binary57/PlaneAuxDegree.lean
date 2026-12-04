import Binary57.PlaneSpectrum19
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (addDeg mulDeg sumDeg constDeg)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem half_floor_bits {G:Type*} [AddCommGroup G] [Module F G] {I:Type*}
    (P:Finset I) (l:I→G→ₗ[F] F) : degreeLE 2 (fun x:G=>(((∑ i∈P,(l i x).val)/2:ℕ):F)) := by
  classical
  have lin (i:I):degreeLE 1 (fun x:G=>l i x):=by intro a b x; simp [diff,map_add]
  induction P using Finset.induction_on with
  | empty => simpa using constDeg (G:=G) 2 0
  | insert i P hi ih =>
    let g (x:G):=∑ j∈P,(l j x).val
    have eq (x:G) : (((∑ j∈insert i P,(l j x).val)/2:ℕ):F)=((g x/2:ℕ):F)+l i x*∑ j∈P,l j x := by
      rw [Finset.sum_insert hi]; change ((((l i x).val+g x)/2:ℕ):F)=_
      have par:(g x:F)=∑ j∈P,l j x:=by simp [g]
      rw [←par]; rcases Binary60.Low.bitCases (l i x) with q|q
      · simp [q]
      · rw [q,ZMod.val_one,one_mul]
        have ar:(1+g x)/2=g x/2+g x%2:=by omega
        rw [ar,Nat.cast_add,ZMod.natCast_mod]
    simp_rw [eq]; exact addDeg 2 ih (mulDeg 1 1 (lin i) (sumDeg 1 P _ (fun j _=>lin j)))

noncomputable def auxG (h:ℕ) (y:Word 6) : F :=
  ((D.aConst y/2:ℕ):F)+(if h%2=0 then 0 else D.quotientPair D.markSum y)+D.qBase y-(rho h:F)

theorem selected_half_quad : degreeLE 2 (fun x:Word 6=>((D.aConst x/2:ℕ):F)) := by
  exact half_floor_bits (D.group 0) D.phaseLin

theorem qBase_degree (ev:∀ x:C,2∣wt x.val) : degreeLE 2 D.qBase := by
  exact degree_precomp 2 D.sectionL.toAddMonoidHom (fun y:C=>halfBit y.val) (halfWeight_degree C ev)

theorem aux_quadratic (ev:∀ x:C,2∣wt x.val) (h:ℕ) : degreeLE 2 (D.auxG h) := by
  have first:degreeLE 2 (fun x:Word 6=>((D.aConst x/2:ℕ):F)):=D.selected_half_quad
  have second:degreeLE 2 (fun y:Word 6=>if h%2=0 then (0:F) else D.quotientPair D.markSum y):=by
    by_cases k:h%2=0
    · simpa only [k,ite_true] using constDeg (G:=Word 6) 2 0
    · simp only [if_neg k]; intro a b c x; simp [diff,map_add]
  have q:degreeLE 2 D.qBase:=D.qBase_degree ev
  unfold auxG; simp only [sub_eq_add_neg]
  exact addDeg 2 (addDeg 2 (addDeg 2 first second) q) (constDeg 2 (-(rho h:F)))

theorem aux_parity (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (h:ℕ) (m:D.nConst=2*h+1) (y:Word 6) (nz:y≠0) :
    (D.auxD y:F)=D.auxG h y := by
  have pt:=D.aux_point hk ev br hr h m y; rw [D.signed_eval hr] at pt; simp only [atom,if_neg nz,mul_zero,add_zero] at pt
  have pv:=congrArg ZMod.val (D.eval_parity hr y); rw [ZMod.val_natCast] at pv
  have calcEq:D.auxD y=((D.aConst y/2:ℕ):ℤ)+(if h%2=0 then 0 else ((D.quotientPair D.markSum y).val:ℤ))+
      (D.qBase y).val-rho h:=by unfold eps at pt; split_ifs at pt ⊢ <;> omega
  rw [calcEq]; unfold auxG; split_ifs <;> simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_zero,ZMod.natCast_zmod_val]
end Binary57.Chart
