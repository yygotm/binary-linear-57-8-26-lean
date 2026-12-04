import Binary57.NineOneAggregateChecked
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem profile0At0 : checkProfile ((types 0)[0]!)=true := by decide +kernel

theorem profile0At1 : checkProfile ((types 0)[1]!)=true := by decide +kernel

theorem profile0At2 : checkProfile ((types 0)[2]!)=true := by decide +kernel

end Binary57.NineOneAggregate
