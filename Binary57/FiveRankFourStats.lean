import Binary57.FiveRankFourBounds
namespace Binary57.FiveRankFour
open BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
theorem reduced_cost1 : ∀ c:Word 5,dot (reducedFeat 0) c=1→lowerMass c≤19→
    (Finset.univ.filter (fun x:Word 6=>v x=2 ∧ dot (reducedFeat x) c=1)).card=15 := by decide +kernel

theorem model_two_count : (Finset.univ.filter (fun x:Word 6=>v x=2)).card=39 := by decide +kernel
theorem model_four_count : (Finset.univ.filter (fun x:Word 6=>v x=4)).card=7 := by decide +kernel
theorem model_square : ∑ x:Word 6,(v x)^2=268 := by decide +kernel
theorem model_range : ∀ x:Word 6,v x=0 ∨ v x=2 ∨ v x=4 := by decide +kernel
end Binary57.FiveRankFour
