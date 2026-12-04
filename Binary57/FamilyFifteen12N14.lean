import Binary57.FamilyFifteen12Index
import Binary57.ScalarFifteen091
import Binary57.ScalarFifteen092
import Binary57.ScalarFifteen093
import Binary57.ScalarFifteen094
namespace Binary57.LocalPrices.FamilyFifteen12
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,20), (962,18), (13444,20), (14150,16), (20492,18), (21454,16), (26442,18), (36992,22), (41988,16), (42950,18), (49292,28), (49998,20), (62472,18)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 962, 13444, 14150, 20492, 21454, 25736, 26442]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen091.prices[3]) (cert_member ScalarArchive.ScalarFifteen091.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen091.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen094.prices[6]) (cert_member ScalarArchive.ScalarFifteen094.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen094.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen091.prices[5]) (cert_member ScalarArchive.ScalarFifteen091.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen091.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen091.prices[7]) (cert_member ScalarArchive.ScalarFifteen091.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen091.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen092.prices[1]) (cert_member ScalarArchive.ScalarFifteen092.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen092.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen092.prices[3]) (cert_member ScalarArchive.ScalarFifteen092.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen092.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen092.prices[4]) (cert_member ScalarArchive.ScalarFifteen092.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen092.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen092.prices[6]) (cert_member ScalarArchive.ScalarFifteen092.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen092.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[36992, 37698, 41988, 42950, 49292, 49998, 62472, 63434]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen093.prices[0]) (cert_member ScalarArchive.ScalarFifteen093.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen093.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen093.prices[1]) (cert_member ScalarArchive.ScalarFifteen093.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen093.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen093.prices[3]) (cert_member ScalarArchive.ScalarFifteen093.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen093.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen093.prices[5]) (cert_member ScalarArchive.ScalarFifteen093.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen093.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen093.prices[7]) (cert_member ScalarArchive.ScalarFifteen093.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen093.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen094.prices[1]) (cert_member ScalarArchive.ScalarFifteen094.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen094.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen094.prices[3]) (cert_member ScalarArchive.ScalarFifteen094.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen094.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen094.prices[4]) (cert_member ScalarArchive.ScalarFifteen094.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen094.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 962, 13444, 14150, 20492, 21454, 25736, 26442] ∨ b∈[36992, 37698, 41988, 42950, 49292, 49998, 62472, 63434] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen12
