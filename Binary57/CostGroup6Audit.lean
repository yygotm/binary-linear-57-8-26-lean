import Binary57.CostGroup6
namespace Binary57.Cost
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checkedG6_0 : partG6_0.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem checkedG6_1 : partG6_1.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem checkedG6_2 : partG6_2.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem checkedG6_3 : partG6_3.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem checkedG6_4 : partG6_4.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem checkedG6_5 : partG6_5.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem checkedG6_6 : partG6_6.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem checkedG6_7 : partG6_7.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem checkedG6_8 : partG6_8.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem checkedG6_9 : partG6_9.all (fun e => check 46 e.1 weightsG6 e.2) = true := by decide +kernel
theorem verifiedG6 : entriesG6.all (fun e => check 46 e.1 weightsG6 e.2) = true := by
  simp only [entriesG6,List.all_append,checkedG6_0, checkedG6_1, checkedG6_2, checkedG6_3, checkedG6_4, checkedG6_5, checkedG6_6, checkedG6_7, checkedG6_8, checkedG6_9,Bool.and_self]
end Binary57.Cost
