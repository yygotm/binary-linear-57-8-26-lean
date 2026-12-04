import Binary57.NineOneModes
namespace Binary57.NineOneModes
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
theorem sampleMode : checked [94,92,36,3,4,16,8,0,2]=true := by decide +kernel
theorem perturbedMode : passes ⟨0,0,-91,-363⟩ ⟨32,0,0,0⟩ 0=false := by decide +kernel
theorem exactMode : passes ⟨0,0,-91,-364⟩ ⟨32,0,0,0⟩ 0=true := by decide +kernel
end Binary57.NineOneModes
