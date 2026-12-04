import Binary57.Seven5Data
import Binary57.SevenFiveNormal
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic PairNormal
open LocalPrices.Seven5 (v)
open Marks.StarFrame (Q4)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def axes5 : Word 6→ₗ[F] Word 4×Word 2 where
  toFun x := (fun i=>x (i.castAdd 2),fun i=>x (i.natAdd 4))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def toProduct5 : Word 6≃ₗ[F] Word 4×Word 2 where
  __ := axes5
  invFun y := Fin.append y.1 y.2
  left_inv := by decide +kernel
  right_inv := by decide +kernel
def q5 (x:Word 6):F:=Q4 (toProduct5 x).1+(toProduct5 x).2 0*(toProduct5 x).2 1
noncomputable def modelFin : Fin 5 ⊕ Fin 2 ≃ Fin 7 :=
  Equiv.ofBijective (Sum.elim checkFive free5) (by decide)
def marks5 (i:Fin 5 ⊕ Fin 2):Word 6 :=
  Sum.elim (fun j=>toProduct5.symm (ref5 j)) (fun j=>toProduct5.symm (0,unit 2 j)) i
def evaluate5 (x:Word 6):ℕ:=∑ i,(q5 (x+marks5 i)+q5 x+q5 (marks5 i)).val

theorem heights5 : ∀ x:Word 6,x≠0 → v x=(evaluate5 x:ℤ)-3+2*((q5 x).val:ℤ) := by decide +kernel

theorem five_mass_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=7) (empty:nonsing C=∅)
    (w:Word 7) (ell:wt w=5) (ran:(D.siteEval m).range=(Binary60.dotLin w).ker) :
    ∃ M:MassModel D v,∀ x,D.qBase (M.coord x)=q5 x ∧ D.aConst (M.coord x)=evaluate5 x := by
  obtain ⟨p,J,eq⟩:=site_model D hk hd ev (by omega) m w (by omega) ran
  rw [ell] at eq
  obtain ⟨R,K,k1,k2,q⟩:=five_normal D hk hd ev hf hi br hr m empty p J eq
  let E := toProduct5.trans K
  have Eqp (x:Word 6):D.qBase (E x)=q5 x:=q (toProduct5 x).1 (toProduct5 x).2
  let g:Fin 5 ⊕ Fin 2 ≃ Fin 7 := ((Equiv.sumCongr R (Equiv.refl _)).trans modelFin).trans p
  have z (i:Fin 5 ⊕ Fin 2):E (marks5 i)=D.markedAt m (g i):=by
    cases i with
    | inl j =>
      change K (toProduct5 (toProduct5.symm (ref5 j)))=D.markedAt m (p (checkFive (R j)))
      rw [toProduct5.apply_symm_apply,k1]
    | inr j =>
      change K (toProduct5 (toProduct5.symm (0,unit 2 j)))=D.markedAt m (p (free5 j))
      rw [toProduct5.apply_symm_apply,k2]
  have wtE (x:Word 6):D.aConst (E x)=evaluate5 x:=by
    rw [←D.site_weight m,wt,norm_eq_sum,←Equiv.sum_comp g (fun i=>(D.siteEval m (E x) i).val)]
    apply Finset.sum_congr rfl
    intro i _
    rw [D.markedAt_eval m hr,←z]
    have h:=D.base_add_symm ev (E x) (E (marks5 i))
    rw [←map_add,Eqp,Eqp,Eqp] at h
    have t:D.quotientPair (E (marks5 i)) (E x)=q5 (x+marks5 i)+q5 x+q5 (marks5 i):=by
      rw [show D.quotientPair (E (marks5 i)) (E x)=D.quotientPair (E x) (E (marks5 i)) from dot_comm _ _]
      have zero (a:F):a+a=0:=CharTwo.add_self_eq_zero _
      linear_combination -h - zero (q5 x) - zero (q5 (marks5 i))
    exact congrArg ZMod.val t
  refine ⟨⟨E,fun x nz=>?_⟩,fun x=>⟨Eqp x,wtE x⟩⟩
  have lam:=D.heights_plane hk ev (by omega) (E x)
  rw [m,Eqp,wtE] at lam
  rw [heights5 x nz]
  change 2*D.layerMass (E x)=_ at lam
  omega
end Binary57.Chart.SevenEval
