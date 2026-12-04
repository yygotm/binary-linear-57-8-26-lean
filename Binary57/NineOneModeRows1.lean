import Binary57.NineOneModes
namespace Binary57.NineOneModes
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
theorem checked3 : checked (spectra[3]!)=true := by decide +kernel
theorem checked4 : checked (spectra[4]!)=true := by decide +kernel
theorem checked5 : checked (spectra[5]!)=true := by decide +kernel
end Binary57.NineOneModes
