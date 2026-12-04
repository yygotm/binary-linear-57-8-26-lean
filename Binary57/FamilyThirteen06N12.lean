import Binary57.FamilyThirteen06Index
import Binary57.ScalarThirteen046
import Binary57.ScalarThirteen047
import Binary57.ScalarThirteen048
import Binary57.ScalarThirteen049
namespace Binary57.LocalPrices.FamilyThirteen06
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,20), (7830,20), (8914,25), (15428,25), (17544,21), (26202,24), (30924,22), (35088,22), (38790,26), (43970,17), (46420,17), (52632,21), (61258,22), (61916,24)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen046.prices[2]) (cert_member ScalarArchive.ScalarThirteen046.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen049.prices[4]) (cert_member ScalarArchive.ScalarThirteen049.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen049.prices[6]) (cert_member ScalarArchive.ScalarThirteen049.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen046.prices[4]) (cert_member ScalarArchive.ScalarThirteen046.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen046.prices[6]) (cert_member ScalarArchive.ScalarThirteen046.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen046.prices[7]) (cert_member ScalarArchive.ScalarThirteen046.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen047.prices[1]) (cert_member ScalarArchive.ScalarThirteen047.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen047.prices[3]) (cert_member ScalarArchive.ScalarThirteen047.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_16 (b:ℕ) (mem:b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen047.prices[5]) (cert_member ScalarArchive.ScalarThirteen047.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen047.prices[7]) (cert_member ScalarArchive.ScalarThirteen047.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen048.prices[1]) (cert_member ScalarArchive.ScalarThirteen048.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen048.prices[3]) (cert_member ScalarArchive.ScalarThirteen048.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_24 (b:ℕ) (mem:b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen048.prices[5]) (cert_member ScalarArchive.ScalarThirteen048.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen048.prices[6]) (cert_member ScalarArchive.ScalarThirteen048.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen049.prices[0]) (cert_member ScalarArchive.ScalarThirteen049.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen049.prices[2]) (cert_member ScalarArchive.ScalarThirteen049.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111] ∨ b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335] ∨ b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103] ∨ b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify12_0 b e
  · exact classify12_8 b e
  · exact classify12_16 b e
  · exact classify12_24 b e

end Binary57.LocalPrices.FamilyThirteen06
