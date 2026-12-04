import Binary57.EllipticPlaneReduction
import Binary57.RamseyEightControl
import Binary57.LargeFrequencies
import Binary57.NineSupportGram
import Binary57.JointHalfLoss
import Binary57.SquaredScalarWalsh
namespace Binary57.Audit
open Binary58 BinaryBasics CodeArithmetic Marks

theorem plane_only_expanded
    (d26:¬∃ C:Submodule (ZMod 2) (Fin 55→ZMod 2),
      Module.finrank (ZMod 2) C=7 ∧ ∀ x∈C,x≠0 → 26≤hammingNorm x) :
    (∃ C:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) C=8 ∧
      ∀ x∈C,x≠0 → 26≤hammingNorm x) ↔
    ∃ E:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) E=8 ∧
      (∀ x∈E,x≠0 → 26≤hammingNorm x) ∧ (∀ x:E,2∣hammingNorm x.val) ∧ full E ∧ Function.Injective (column E) ∧
      delta E=112 ∧ Module.finrank (ZMod 2) (radical E)=2 ∧ (∀ D:Chart E 6 2,PlaneRestrictions D) ∧
      (∀ x:E,hammingNorm x.val≤44) ∧ 11≤Binary60.lines E Finset.univ :=
  ellipticPlaneReduction d26

#check ellipticPlaneReduction
#check plane_only_expanded
#print axioms Marks.no120
#print axioms Marks.ExceptionPlane.lift_sum
#print axioms RamseyEight.degree4_impossible
#print axioms RamseyEight.bad4_rejected
#print axioms Chart.large_frequency
#print axioms Chart.support_gram
#print axioms Chart.halfMass_degree
#print axioms Chart.joint_loss
#print axioms Chart.squared_signal_mod
#print axioms ellipticPlaneReduction
#print axioms plane_only_expanded
end Binary57.Audit
