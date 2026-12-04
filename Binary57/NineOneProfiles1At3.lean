import Binary57.NineOneAggregateChecked
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem profile1At3 : checkProfile ((types 1)[3]!)=true := by decide +kernel

theorem profile1At4 : checkProfile ((types 1)[4]!)=true := by decide +kernel

theorem profile1At5 : checkProfile ((types 1)[5]!)=true := by decide +kernel

end Binary57.NineOneAggregate
