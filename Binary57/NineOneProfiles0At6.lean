import Binary57.NineOneAggregateChecked
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem profile0At6 : checkProfile ((types 0)[6]!)=true := by decide +kernel

theorem profile0At7 : checkProfile ((types 0)[7]!)=true := by decide +kernel

theorem profile0At8 : checkProfile ((types 0)[8]!)=true := by decide +kernel

end Binary57.NineOneAggregate
