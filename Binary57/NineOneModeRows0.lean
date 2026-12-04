import Binary57.NineOneModes
namespace Binary57.NineOneModes
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
theorem checked0 : checked (spectra[0]!)=true := by decide +kernel
theorem checked1 : checked (spectra[1]!)=true := by decide +kernel
theorem checked2 : checked (spectra[2]!)=true := by decide +kernel
end Binary57.NineOneModes
