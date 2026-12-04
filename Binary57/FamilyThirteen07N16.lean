import Binary57.FamilyThirteen07Index
import Binary57.ScalarThirteen060
import Binary57.ScalarThirteen061
import Binary57.ScalarThirteen062
import Binary57.ScalarThirteen063
namespace Binary57.LocalPrices.FamilyThirteen07
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(751,21), (6263,21), (11751,20), (20183,16), (25055,15), (31559,17), (39375,16), (44127,15), (46791,17), (53103,21), (54775,21), (64255,16)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 751, 6263, 6808, 11751, 12040, 13712, 14207]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen063.prices[5]) (cert_member ScalarArchive.ScalarThirteen063.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen063.prices[1]) (cert_member ScalarArchive.ScalarThirteen063.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen060.prices[3]) (cert_member ScalarArchive.ScalarThirteen060.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen060.prices[4]) (cert_member ScalarArchive.ScalarThirteen060.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen060.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[19512, 20183, 21583, 22176, 25055, 25392, 31144, 31559]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen060.prices[6]) (cert_member ScalarArchive.ScalarThirteen060.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen060.prices[7]) (cert_member ScalarArchive.ScalarThirteen060.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen061.prices[1]) (cert_member ScalarArchive.ScalarThirteen061.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen061.prices[3]) (cert_member ScalarArchive.ScalarThirteen061.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen061.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_16 (b:ℕ) (mem:b∈[33208, 33623, 39375, 39712, 44127, 44720, 46120, 46791]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen061.prices[4]) (cert_member ScalarArchive.ScalarThirteen061.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen061.prices[6]) (cert_member ScalarArchive.ScalarThirteen061.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen062.prices[0]) (cert_member ScalarArchive.ScalarThirteen062.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen062.prices[2]) (cert_member ScalarArchive.ScalarThirteen062.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen062.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_24 (b:ℕ) (mem:b∈[52608, 53103, 54775, 55064, 57447, 57992, 63504, 64255]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen062.prices[4]) (cert_member ScalarArchive.ScalarThirteen062.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen062.prices[6]) (cert_member ScalarArchive.ScalarThirteen062.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen062.prices[7]) (cert_member ScalarArchive.ScalarThirteen062.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen063.prices[3]) (cert_member ScalarArchive.ScalarThirteen063.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen063.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 751, 6263, 6808, 11751, 12040, 13712, 14207] ∨ b∈[19512, 20183, 21583, 22176, 25055, 25392, 31144, 31559] ∨ b∈[33208, 33623, 39375, 39712, 44127, 44720, 46120, 46791] ∨ b∈[52608, 53103, 54775, 55064, 57447, 57992, 63504, 64255] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify16_0 b e
  · exact classify16_8 b e
  · exact classify16_16 b e
  · exact classify16_24 b e

end Binary57.LocalPrices.FamilyThirteen07
