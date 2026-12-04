import Binary57.FamilyThirteen00Index
import Binary57.ScalarThirteen011
import Binary57.ScalarThirteen012
import Binary57.ScalarThirteen013
import Binary57.ScalarThirteen014
import Binary57.ScalarThirteen015
import Binary57.ScalarThirteen016
import Binary57.ScalarThirteen017
namespace Binary57.LocalPrices.FamilyThirteen00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(1231,19), (1999,17), (7423,17), (8191,19), (25855,17), (26623,19), (31951,23), (32719,17), (44045,11), (44813,17), (46141,13), (46909,11), (52285,13), (53053,11), (54285,11), (55053,17)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 768, 1231, 1999, 6192, 6960, 7423, 8191]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen011.prices[5]) (cert_member ScalarArchive.ScalarThirteen011.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen012.prices[2]) (cert_member ScalarArchive.ScalarThirteen012.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen016.prices[7]) (cert_member ScalarArchive.ScalarThirteen016.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen017.prices[1]) (cert_member ScalarArchive.ScalarThirteen017.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen017.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[10510, 10766, 11713, 11969, 12606, 12862, 13809, 14065]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen011.prices[2]) (cert_member ScalarArchive.ScalarThirteen011.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen011.prices[3]) (cert_member ScalarArchive.ScalarThirteen011.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen011.prices[6]) (cert_member ScalarArchive.ScalarThirteen011.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen011.prices[7]) (cert_member ScalarArchive.ScalarThirteen011.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen011.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_16 (b:ℕ) (mem:b∈[18750, 19006, 19953, 20209, 20750, 21006, 21953, 22209]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen012.prices[0]) (cert_member ScalarArchive.ScalarThirteen012.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen012.prices[3]) (cert_member ScalarArchive.ScalarThirteen012.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen012.prices[4]) (cert_member ScalarArchive.ScalarThirteen012.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen012.prices[5]) (cert_member ScalarArchive.ScalarThirteen012.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen012.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_24 (b:ℕ) (mem:b∈[24624, 25392, 25855, 26623, 30720, 31488, 31951, 32719]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen012.prices[7]) (cert_member ScalarArchive.ScalarThirteen012.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen013.prices[1]) (cert_member ScalarArchive.ScalarThirteen013.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen013.prices[3]) (cert_member ScalarArchive.ScalarThirteen013.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen013.prices[5]) (cert_member ScalarArchive.ScalarThirteen013.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen013.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_32 (b:ℕ) (mem:b∈[33228, 33484, 34051, 34307, 39420, 39676, 40243, 40499]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen013.prices[6]) (cert_member ScalarArchive.ScalarThirteen013.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen013.prices[7]) (cert_member ScalarArchive.ScalarThirteen013.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen014.prices[0]) (cert_member ScalarArchive.ScalarThirteen014.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen014.prices[1]) (cert_member ScalarArchive.ScalarThirteen014.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen014.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_40 (b:ℕ) (mem:b∈[43202, 43970, 44045, 44813, 45298, 46066, 46141, 46909]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen014.prices[3]) (cert_member ScalarArchive.ScalarThirteen014.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen014.prices[5]) (cert_member ScalarArchive.ScalarThirteen014.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen014.prices[7]) (cert_member ScalarArchive.ScalarThirteen014.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen015.prices[1]) (cert_member ScalarArchive.ScalarThirteen015.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen015.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_48 (b:ℕ) (mem:b∈[51442, 52210, 52285, 53053, 53442, 54210, 54285, 55053]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen015.prices[3]) (cert_member ScalarArchive.ScalarThirteen015.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen015.prices[5]) (cert_member ScalarArchive.ScalarThirteen015.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen015.prices[7]) (cert_member ScalarArchive.ScalarThirteen015.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen016.prices[1]) (cert_member ScalarArchive.ScalarThirteen016.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen016.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_56 (b:ℕ) (mem:b∈[57852, 58108, 58675, 58931, 63948, 64204, 64771, 65027]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen016.prices[2]) (cert_member ScalarArchive.ScalarThirteen016.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen016.prices[3]) (cert_member ScalarArchive.ScalarThirteen016.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen016.prices[4]) (cert_member ScalarArchive.ScalarThirteen016.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen016.prices[5]) (cert_member ScalarArchive.ScalarThirteen016.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen016.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 768, 1231, 1999, 6192, 6960, 7423, 8191] ∨ b∈[10510, 10766, 11713, 11969, 12606, 12862, 13809, 14065] ∨ b∈[18750, 19006, 19953, 20209, 20750, 21006, 21953, 22209] ∨ b∈[24624, 25392, 25855, 26623, 30720, 31488, 31951, 32719] ∨ b∈[33228, 33484, 34051, 34307, 39420, 39676, 40243, 40499] ∨ b∈[43202, 43970, 44045, 44813, 45298, 46066, 46141, 46909] ∨ b∈[51442, 52210, 52285, 53053, 53442, 54210, 54285, 55053] ∨ b∈[57852, 58108, 58675, 58931, 63948, 64204, 64771, 65027] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify16_0 b e
  · exact classify16_8 b e
  · exact classify16_16 b e
  · exact classify16_24 b e
  · exact classify16_32 b e
  · exact classify16_40 b e
  · exact classify16_48 b e
  · exact classify16_56 b e

end Binary57.LocalPrices.FamilyThirteen00
