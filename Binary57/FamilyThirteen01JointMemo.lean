import Binary57.FamilyThirteen01JointData
namespace Binary57.LocalPrices.FamilyThirteen01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

open JointCheck
theorem memo_checked : ∀ p h,memo p h=highRow data roots p h:=by decide +kernel
theorem whole_fast (a b:ℕ):wholeFast a b=whole a b:=by
  unfold wholeFast whole
  rw [cached_high_eq index sizes ![a,b,a^^^b] roots memo memo_checked]

end Binary57.LocalPrices.FamilyThirteen01
