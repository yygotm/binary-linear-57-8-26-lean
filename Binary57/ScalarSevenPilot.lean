import Binary57.ScalarSeven
namespace Binary57.ScalarSeven
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def pilot : Cert 4 where
  den := 8
  freq := fun i => #[0, 22, 31, 9][i.val]!
  slope := fun i => #[-1, -1, 1, -1][i.val]!
  price := fun i => #[20, 4, 4, 4, 12, 12, 4, 4, 4, 12, 12, 4, 12, 4, 12, 4, 4, 12, 12, 12, 4, 12, 4, 4, 4, 4, 4, 12, 4, 4, 12][i.val]!

theorem pilot_valid : valid pilot 22 43712 := by decide +kernel
end Binary57.ScalarSeven
