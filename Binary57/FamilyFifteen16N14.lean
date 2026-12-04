import Binary57.FamilyFifteen16Index
import Binary57.ScalarFifteen106
import Binary57.ScalarFifteen107
import Binary57.ScalarFifteen108
import Binary57.ScalarFifteen109
namespace Binary57.LocalPrices.FamilyFifteen16
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,20), (2310,20), (8578,18), (10372,20), (21536,18), (23846,16), (30114,18), (31908,28), (38274,16), (40068,22), (46080,19), (48390,20), (51364,18), (57376,20)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 2310, 8578, 10372, 21536, 23846, 30114, 31908]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen106.prices[0]) (cert_member ScalarArchive.ScalarFifteen106.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen106.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen106.prices[6]) (cert_member ScalarArchive.ScalarFifteen106.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen106.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen109.prices[4]) (cert_member ScalarArchive.ScalarFifteen109.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen109.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen106.prices[2]) (cert_member ScalarArchive.ScalarFifteen106.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen106.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen106.prices[4]) (cert_member ScalarArchive.ScalarFifteen106.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen106.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen107.prices[0]) (cert_member ScalarArchive.ScalarFifteen107.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen107.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen107.prices[2]) (cert_member ScalarArchive.ScalarFifteen107.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen107.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen107.prices[4]) (cert_member ScalarArchive.ScalarFifteen107.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen107.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[38274, 40068, 46080, 48390, 49570, 51364, 57376, 59686]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen107.prices[6]) (cert_member ScalarArchive.ScalarFifteen107.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen107.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen108.prices[0]) (cert_member ScalarArchive.ScalarFifteen108.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen108.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen108.prices[2]) (cert_member ScalarArchive.ScalarFifteen108.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen108.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen108.prices[4]) (cert_member ScalarArchive.ScalarFifteen108.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen108.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen108.prices[5]) (cert_member ScalarArchive.ScalarFifteen108.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen108.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen108.prices[7]) (cert_member ScalarArchive.ScalarFifteen108.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen108.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen109.prices[1]) (cert_member ScalarArchive.ScalarFifteen109.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen109.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen109.prices[2]) (cert_member ScalarArchive.ScalarFifteen109.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen109.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2310, 8578, 10372, 21536, 23846, 30114, 31908] ∨ b∈[38274, 40068, 46080, 48390, 49570, 51364, 57376, 59686] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen16
