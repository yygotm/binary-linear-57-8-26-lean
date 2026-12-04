import Binary57.NineOneAggregateChecked
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem profile1At6 : checkProfile ((types 1)[6]!)=true := by decide +kernel

theorem profile1At7 : checkProfile ((types 1)[7]!)=true := by decide +kernel

theorem profile1At8 : checkProfile ((types 1)[8]!)=true := by decide +kernel

end Binary57.NineOneAggregate
