import Binary57.CostGroup5
namespace Binary57.Cost
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checkedG5_0 : partG5_0.all (fun e => check 48 e.1 weightsG5 e.2) = true := by decide +kernel
theorem checkedG5_1 : partG5_1.all (fun e => check 48 e.1 weightsG5 e.2) = true := by decide +kernel
theorem checkedG5_2 : partG5_2.all (fun e => check 48 e.1 weightsG5 e.2) = true := by decide +kernel
theorem verifiedG5 : entriesG5.all (fun e => check 48 e.1 weightsG5 e.2) = true := by
  simp only [entriesG5,List.all_append,checkedG5_0, checkedG5_1, checkedG5_2,Bool.and_self]
end Binary57.Cost
