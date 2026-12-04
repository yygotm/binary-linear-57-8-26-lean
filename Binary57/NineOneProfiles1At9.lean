import Binary57.NineOneAggregateChecked
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem profile1At9 : checkProfile ((types 1)[9]!)=true := by decide +kernel

theorem profile1At10 : checkProfile ((types 1)[10]!)=true := by decide +kernel

theorem profile1At11 : checkProfile ((types 1)[11]!)=true := by decide +kernel

end Binary57.NineOneAggregate
