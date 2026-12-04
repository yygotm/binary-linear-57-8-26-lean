import Binary57.NineOneAggregateChecked
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem profile0At3 : checkProfile ((types 0)[3]!)=true := by decide +kernel

theorem profile0At4 : checkProfile ((types 0)[4]!)=true := by decide +kernel

theorem profile0At5 : checkProfile ((types 0)[5]!)=true := by decide +kernel

end Binary57.NineOneAggregate
