import Binary57.EllipticPricePilot
namespace Binary57.Marks
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem prices_first : ∀ a b:Kind57,coversPair 0 a b := by decide +kernel
end Binary57.Marks
