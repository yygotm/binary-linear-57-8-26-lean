import Binary57.MarkSum
import Binary57.PlaneCharacter
import Binary57.MassTwo
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def planeMarkMass (p:Word 6) : ℤ:=∑ i∈D.group 0,atom (D.frequency i) p
def eps (h:ℕ) : ℤ:=if h%2=0 then -1 else 1
def rho (h:ℕ) : ℤ:=((h+1)/2:ℕ)
noncomputable def signedMarks (h:ℕ) (p:Word 6) : ℤ:=D.planeMarkMass p+eps h*atom D.markSum p
noncomputable def multEval (Y:Word 6→ℤ) (y:Word 6) : ℤ:=∑ p,Y p*((D.quotientPair p y).val:ℤ)
noncomputable def auxD (y:Word 6) : ℤ:=if y=0 then 0 else (∑ u,D.ht y u)/2

theorem signed_eval (hr:Module.finrank F (radical C)=2) (h:ℕ) (y:Word 6) :
    D.multEval (D.signedMarks h) y=D.aConst y+eps h*((D.quotientPair D.markSum y).val:ℤ) := by
  unfold multEval signedMarks planeMarkMass
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc,←Finset.mul_sum,atom_obs]
  rw [Finset.sum_comm]; simp only [atom_obs,aConst,Nat.cast_sum]
  simp only [atom,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply congrArg (·+eps h*((D.quotientPair D.markSum y).val:ℤ)); apply Finset.sum_congr rfl; intro i mi
  have mark:i∈selected C:=marked_group D hr ▸ mi
  rw [D.phase_frequency i (Finset.mem_filter.mp mark).2]

theorem signed_mass (h:ℕ) (m:D.nConst=2*h+1) :
    (∑ p,D.signedMarks h p)=4*rho h := by
  simp only [signedMarks,planeMarkMass,Finset.sum_add_distrib,←Finset.mul_sum,atom_sum,mul_one]
  rw [Finset.sum_comm]; simp only [atom,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,nsmul_eq_mul,mul_one]
  change (D.nConst:ℤ)+eps h=4*rho h; rw [m]; unfold eps rho; split_ifs <;> omega

theorem signed_zero (hr:Module.finrank F (radical C)=2) (hf:full C) (s:D.markSum≠0) (h:ℕ) :
    D.signedMarks h 0=0 := by
  have vanish (i:Fin 57) (m:i∈D.group 0) : atom (D.frequency i) 0=0:=by
    have sel:i∈selected C:=marked_group D hr ▸ m
    simp [atom,Ne.symm (D.frequency_ne hf i (Finset.mem_filter.mp sel).2)]
  rw [signedMarks,planeMarkMass,Finset.sum_eq_zero vanish]; simp [atom,Ne.symm s]

theorem aux_point (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (h:ℕ) (m:D.nConst=2*h+1) (y:Word 6) :
    2*D.auxD y=D.multEval (D.signedMarks h) y+2*(D.qBase y).val-2*rho h+2*rho h*atom 0 y := by
  rw [D.signed_eval hr]
  by_cases z:y=0
  · subst y; simp [auxD,atom,qBase,halfBit,aConst]
  have eq:=D.heights_plane hk ev (by omega) y; rw [m] at eq
  have par:=congrArg ZMod.val (D.eval_parity hr y); rw [ZMod.val_natCast] at par
  simp only [auxD,if_neg z,atom,mul_zero,add_zero]
  unfold eps rho; split_ifs <;> omega
end Binary57.Chart
