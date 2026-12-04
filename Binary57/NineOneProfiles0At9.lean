import Binary57.NineOneAggregateChecked
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem profile0At9 : checkProfile ((types 0)[9]!)=true := by decide +kernel

end Binary57.NineOneAggregate
