import Binary57.NineOneModes
namespace Binary57.NineOneModes
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
theorem checked9 : checked (spectra[9]!)=true := by decide +kernel
theorem checked10 : checked (spectra[10]!)=true := by decide +kernel
theorem checked11 : checked (spectra[11]!)=true := by decide +kernel
end Binary57.NineOneModes
