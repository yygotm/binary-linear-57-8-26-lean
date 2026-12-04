import Binary57.NineOneAggregateChecked
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem profile1At0 : checkProfile ((types 1)[0]!)=true := by decide +kernel

theorem profile1At1 : checkProfile ((types 1)[1]!)=true := by decide +kernel

theorem profile1At2 : checkProfile ((types 1)[2]!)=true := by decide +kernel

end Binary57.NineOneAggregate
