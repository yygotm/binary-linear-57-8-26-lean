import Binary57.CostGroup8
namespace Binary57.Cost
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checkedG8_0 : partG8_0.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem checkedG8_1 : partG8_1.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem checkedG8_2 : partG8_2.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem checkedG8_3 : partG8_3.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem checkedG8_4 : partG8_4.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem checkedG8_5 : partG8_5.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem checkedG8_6 : partG8_6.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem checkedG8_7 : partG8_7.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem checkedG8_8 : partG8_8.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem checkedG8_9 : partG8_9.all (fun e => check 46 e.1 weightsG8 e.2) = true := by decide +kernel
theorem verifiedG8 : entriesG8.all (fun e => check 46 e.1 weightsG8 e.2) = true := by
  simp only [entriesG8,List.all_append,checkedG8_0, checkedG8_1, checkedG8_2, checkedG8_3, checkedG8_4, checkedG8_5, checkedG8_6, checkedG8_7, checkedG8_8, checkedG8_9,Bool.and_self]
end Binary57.Cost
