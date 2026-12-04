import Binary57.NineOneAggregateChecked
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem profile1At12 : checkProfile ((types 1)[12]!)=true := by decide +kernel

theorem profile1At13 : checkProfile ((types 1)[13]!)=true := by decide +kernel

end Binary57.NineOneAggregate
