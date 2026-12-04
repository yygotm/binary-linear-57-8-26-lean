import Binary57.FamilyThirteen06Index
import Binary57.ScalarThirteen049
import Binary57.ScalarThirteen050
import Binary57.ScalarThirteen051
import Binary57.ScalarThirteen052
namespace Binary57.LocalPrices.FamilyThirteen06
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(683,21), (7229,21), (25841,21), (35771,21), (38189,21), (47103,16), (60897,21)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen052.prices[2]) (cert_member ScalarArchive.ScalarThirteen052.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen052.prices[4]) (cert_member ScalarArchive.ScalarThirteen052.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen052.prices[5]) (cert_member ScalarArchive.ScalarThirteen052.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen049.prices[7]) (cert_member ScalarArchive.ScalarThirteen049.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen049.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen050.prices[0]) (cert_member ScalarArchive.ScalarThirteen050.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen050.prices[1]) (cert_member ScalarArchive.ScalarThirteen050.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen050.prices[3]) (cert_member ScalarArchive.ScalarThirteen050.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen050.prices[4]) (cert_member ScalarArchive.ScalarThirteen050.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen050.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_16 (b:ℕ) (mem:b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen050.prices[6]) (cert_member ScalarArchive.ScalarThirteen050.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen051.prices[0]) (cert_member ScalarArchive.ScalarThirteen051.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen051.prices[1]) (cert_member ScalarArchive.ScalarThirteen051.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen051.prices[3]) (cert_member ScalarArchive.ScalarThirteen051.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen051.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_24 (b:ℕ) (mem:b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen051.prices[4]) (cert_member ScalarArchive.ScalarThirteen051.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen051.prices[5]) (cert_member ScalarArchive.ScalarThirteen051.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen051.prices[7]) (cert_member ScalarArchive.ScalarThirteen051.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen052.prices[0]) (cert_member ScalarArchive.ScalarThirteen052.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen052.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111] ∨ b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335] ∨ b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103] ∨ b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify16_0 b e
  · exact classify16_8 b e
  · exact classify16_16 b e
  · exact classify16_24 b e

end Binary57.LocalPrices.FamilyThirteen06
