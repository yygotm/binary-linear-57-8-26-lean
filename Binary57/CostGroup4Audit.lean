import Binary57.CostGroup4
namespace Binary57.Cost
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checkedG4_0 : partG4_0.all (fun e => check 48 e.1 weightsG4 e.2) = true := by decide +kernel
theorem checkedG4_1 : partG4_1.all (fun e => check 48 e.1 weightsG4 e.2) = true := by decide +kernel
theorem verifiedG4 : entriesG4.all (fun e => check 48 e.1 weightsG4 e.2) = true := by
  simp only [entriesG4,List.all_append,checkedG4_0, checkedG4_1,Bool.and_self]
end Binary57.Cost
