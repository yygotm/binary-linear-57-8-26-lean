import Binary57.FamilyEleven03Index
import Binary57.ScalarEleven050
import Binary57.ScalarEleven051
import Binary57.ScalarEleven052
import Binary57.ScalarEleven053
import Binary57.ScalarEleven054
import Binary57.ScalarEleven055
import Binary57.ScalarEleven056
import Binary57.ScalarEleven057
namespace Binary57.LocalPrices.FamilyEleven03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors10 : List (ℕ × ℤ) := [(11775,27), (11912,22), (13704,22), (14079,25), (19780,22), (20019,19), (21811,25), (25548,24), (31675,25), (36036,22), (36787,19), (38067,19), (38852,24), (41548,24), (47436,24), (47675,19), (49911,19), (55799,25), (55936,22), (60543,25), (61192,24)]
def lower10 (b:ℕ):ℤ:=((survivors10.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive10 : ∀ b∈data.masks,lower10 b≤data.budget 10→b∈survivors10.map Prod.fst :=
  by decide +kernel

private theorem classify10_0 (b:ℕ) (mem:b∈[0, 887, 6263, 6912, 11775, 11912, 13704, 14079]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven050.prices[7]) (cert_member ScalarArchive.ScalarEleven050.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven057.prices[3]) (cert_member ScalarArchive.ScalarEleven057.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven057.prices[0]) (cert_member ScalarArchive.ScalarEleven057.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven057.prices[2]) (cert_member ScalarArchive.ScalarEleven057.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven051.prices[1]) (cert_member ScalarArchive.ScalarEleven051.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven051.prices[3]) (cert_member ScalarArchive.ScalarEleven051.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven051.prices[5]) (cert_member ScalarArchive.ScalarEleven051.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven051.prices[7]) (cert_member ScalarArchive.ScalarEleven051.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven051.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_8 (b:ℕ) (mem:b∈[19780, 20019, 21811, 22084, 24763, 25548, 30924, 31675]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven052.prices[1]) (cert_member ScalarArchive.ScalarEleven052.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven052.prices[3]) (cert_member ScalarArchive.ScalarEleven052.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven052.prices[5]) (cert_member ScalarArchive.ScalarEleven052.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven052.prices[6]) (cert_member ScalarArchive.ScalarEleven052.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven052.prices[7]) (cert_member ScalarArchive.ScalarEleven052.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven053.prices[1]) (cert_member ScalarArchive.ScalarEleven053.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven053.prices[2]) (cert_member ScalarArchive.ScalarEleven053.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven053.prices[4]) (cert_member ScalarArchive.ScalarEleven053.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven053.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_16 (b:ℕ) (mem:b∈[36036, 36787, 38067, 38852, 41275, 41548, 47436, 47675]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven053.prices[6]) (cert_member ScalarArchive.ScalarEleven053.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven054.prices[0]) (cert_member ScalarArchive.ScalarEleven054.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven054.prices[2]) (cert_member ScalarArchive.ScalarEleven054.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven054.prices[4]) (cert_member ScalarArchive.ScalarEleven054.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven054.prices[5]) (cert_member ScalarArchive.ScalarEleven054.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven054.prices[7]) (cert_member ScalarArchive.ScalarEleven054.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven055.prices[1]) (cert_member ScalarArchive.ScalarEleven055.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven055.prices[3]) (cert_member ScalarArchive.ScalarEleven055.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven055.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_24 (b:ℕ) (mem:b∈[49536, 49911, 55799, 55936, 60543, 61192, 62472, 63359]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven055.prices[4]) (cert_member ScalarArchive.ScalarEleven055.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven055.prices[6]) (cert_member ScalarArchive.ScalarEleven055.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven056.prices[0]) (cert_member ScalarArchive.ScalarEleven056.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven056.prices[2]) (cert_member ScalarArchive.ScalarEleven056.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven056.prices[4]) (cert_member ScalarArchive.ScalarEleven056.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven056.prices[6]) (cert_member ScalarArchive.ScalarEleven056.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven056.prices[7]) (cert_member ScalarArchive.ScalarEleven056.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven057.prices[1]) (cert_member ScalarArchive.ScalarEleven057.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven057.checked) (by decide +kernel) (by decide +kernel)

theorem classify10 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 10 b (lower10 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 887, 6263, 6912, 11775, 11912, 13704, 14079] ∨ b∈[19780, 20019, 21811, 22084, 24763, 25548, 30924, 31675] ∨ b∈[36036, 36787, 38067, 38852, 41275, 41548, 47436, 47675] ∨ b∈[49536, 49911, 55799, 55936, 60543, 61192, 62472, 63359] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify10_0 b e
  · exact classify10_8 b e
  · exact classify10_16 b e
  · exact classify10_24 b e

end Binary57.LocalPrices.FamilyEleven03
