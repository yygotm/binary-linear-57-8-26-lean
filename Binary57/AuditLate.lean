import Binary57.LateReduction
import Binary57.EightGoodMass
import Binary57.ThirtySixGeometry
import Binary57.TranspositionProjection
import Binary57.EllipticKernelBound
import Binary57.AuditHyperbolic
import Binary57.FourGoodRamsey
import Binary57.GoodTransvections
namespace Binary57.Audit
open Binary58 BinaryBasics CodeArithmetic Marks

theorem late_expanded (d26:¬∃ C:Submodule (ZMod 2) (Fin 55→ZMod 2),
    Module.finrank (ZMod 2) C=7 ∧ ∀ x∈C,x≠0 → 26≤hammingNorm x) :
    (∃ C:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) C=8 ∧
      ∀ x∈C,x≠0 → 26≤hammingNorm x) ↔
    ∃ E:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) E=8 ∧
      (∀ x∈E,x≠0 → 26≤hammingNorm x) ∧ (∀ x:E,2∣hammingNorm x.val) ∧ full E ∧ Function.Injective (column E) ∧
      ((delta E=112 ∧ Module.finrank (ZMod 2) (radical E)=2 ∧ ∀ D:Chart E 6 2,PlaneRestrictions D) ∨
       (delta E=120 ∧ Module.finrank (ZMod 2) (radical E)=0 ∧ (nonsing E).card=8)) ∧
      (∀ x:E,hammingNorm x.val≤44) ∧ 11≤Binary60.lines E Finset.univ := lateReduction d26

#check lateReduction
#check late_expanded
#print PlaneRestrictions
#print axioms afterHyperbolic
#print axioms no136
#print axioms no144
#print axioms elliptic_has_mark
#print axioms elliptic_no_six
#print axioms four_good
#print axioms shift_for_goods
#print axioms Chart.five_positive_closed
#print axioms Chart.high_nonsingular_zero
#print axioms Chart.no_zero_eleven_fifteen
#print axioms Chart.nonzero_unbalanced
#print axioms Chart.thirtysix_excess
#print axioms Chart.thirtysix_slice
#print axioms StarFrame.mixed_restriction
#print axioms Chart.excess_kernel_dim
#print axioms StarFrame.Axes.common_axis
#print axioms elliptic_twelve_cap
#print axioms common_good_bound
#print axioms elliptic_ten_cap
#print axioms elliptic_ten_exception
#print axioms nine_good_frame
#print axioms elliptic_eight_marks
#print axioms eight_good_mass
#print axioms eight_shared_point
#print axioms lateReduction
#print axioms late_expanded
end Binary57.Audit
