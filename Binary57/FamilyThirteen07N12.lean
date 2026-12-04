import Binary57.FamilyThirteen07Index
import Binary57.ScalarThirteen056
import Binary57.ScalarThirteen057
import Binary57.ScalarThirteen058
import Binary57.ScalarThirteen059
import Binary57.ScalarThirteen060
namespace Binary57.LocalPrices.FamilyThirteen07
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,20), (6808,20), (12040,25), (13712,25), (22176,21), (25392,22), (31144,24), (39712,21), (44720,24), (46120,22), (52608,22), (55064,26), (57992,17), (63504,17)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 751, 6263, 6808, 11751, 12040, 13712, 14207]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen056.prices[5]) (cert_member ScalarArchive.ScalarThirteen056.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen060.prices[1]) (cert_member ScalarArchive.ScalarThirteen060.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen056.prices[7]) (cert_member ScalarArchive.ScalarThirteen056.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen057.prices[1]) (cert_member ScalarArchive.ScalarThirteen057.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[19512, 20183, 21583, 22176, 25055, 25392, 31144, 31559]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen057.prices[2]) (cert_member ScalarArchive.ScalarThirteen057.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen057.prices[4]) (cert_member ScalarArchive.ScalarThirteen057.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen057.prices[6]) (cert_member ScalarArchive.ScalarThirteen057.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen058.prices[0]) (cert_member ScalarArchive.ScalarThirteen058.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_16 (b:ℕ) (mem:b∈[33208, 33623, 39375, 39712, 44127, 44720, 46120, 46791]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen058.prices[1]) (cert_member ScalarArchive.ScalarThirteen058.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen058.prices[3]) (cert_member ScalarArchive.ScalarThirteen058.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen058.prices[5]) (cert_member ScalarArchive.ScalarThirteen058.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen058.prices[7]) (cert_member ScalarArchive.ScalarThirteen058.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_24 (b:ℕ) (mem:b∈[52608, 53103, 54775, 55064, 57447, 57992, 63504, 64255]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen059.prices[1]) (cert_member ScalarArchive.ScalarThirteen059.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen059.prices[3]) (cert_member ScalarArchive.ScalarThirteen059.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen059.prices[5]) (cert_member ScalarArchive.ScalarThirteen059.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen059.prices[7]) (cert_member ScalarArchive.ScalarThirteen059.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 751, 6263, 6808, 11751, 12040, 13712, 14207] ∨ b∈[19512, 20183, 21583, 22176, 25055, 25392, 31144, 31559] ∨ b∈[33208, 33623, 39375, 39712, 44127, 44720, 46120, 46791] ∨ b∈[52608, 53103, 54775, 55064, 57447, 57992, 63504, 64255] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify12_0 b e
  · exact classify12_8 b e
  · exact classify12_16 b e
  · exact classify12_24 b e

end Binary57.LocalPrices.FamilyThirteen07
