import Binary57.CostGroup2
namespace Binary57.Cost
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checkedG2_0 : partG2_0.all (fun e => check 48 e.1 weightsG2 e.2) = true := by decide +kernel
theorem verifiedG2 : entriesG2.all (fun e => check 48 e.1 weightsG2 e.2) = true := by
  simp only [entriesG2,List.all_append,checkedG2_0,Bool.and_self]
end Binary57.Cost
