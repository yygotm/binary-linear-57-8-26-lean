import Binary57.CostGroup7
namespace Binary57.Cost
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checkedG7_0 : partG7_0.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_1 : partG7_1.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_2 : partG7_2.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_3 : partG7_3.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_4 : partG7_4.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_5 : partG7_5.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_6 : partG7_6.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_7 : partG7_7.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_8 : partG7_8.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_9 : partG7_9.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_10 : partG7_10.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_11 : partG7_11.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_12 : partG7_12.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_13 : partG7_13.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_14 : partG7_14.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_15 : partG7_15.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_16 : partG7_16.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_17 : partG7_17.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem checkedG7_18 : partG7_18.all (fun e => check 46 e.1 weightsG7 e.2) = true := by decide +kernel
theorem verifiedG7 : entriesG7.all (fun e => check 46 e.1 weightsG7 e.2) = true := by
  simp only [entriesG7,List.all_append,checkedG7_0, checkedG7_1, checkedG7_2, checkedG7_3, checkedG7_4, checkedG7_5, checkedG7_6, checkedG7_7, checkedG7_8, checkedG7_9, checkedG7_10, checkedG7_11, checkedG7_12, checkedG7_13, checkedG7_14, checkedG7_15, checkedG7_16, checkedG7_17, checkedG7_18,Bool.and_self]
end Binary57.Cost
