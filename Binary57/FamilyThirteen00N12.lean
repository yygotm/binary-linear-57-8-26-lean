import Binary57.FamilyThirteen00Index
import Binary57.ScalarThirteen003
import Binary57.ScalarThirteen004
import Binary57.ScalarThirteen005
import Binary57.ScalarThirteen006
import Binary57.ScalarThirteen007
import Binary57.ScalarThirteen008
import Binary57.ScalarThirteen009
import Binary57.ScalarThirteen010
import Binary57.ScalarThirteen011
namespace Binary57.LocalPrices.FamilyThirteen00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,12), (768,16), (6192,14), (6960,14), (10510,12), (10766,20), (12606,19), (12862,19), (18750,19), (19006,19), (20750,20), (21006,12), (24624,14), (25392,14), (30720,16), (31488,18), (33228,20), (33484,20), (39420,19), (39676,19), (43202,19), (43970,14), (45298,18), (46066,20), (51442,18), (52210,20), (53442,19), (54210,14), (57852,19), (58108,19), (63948,14), (64204,14)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 768, 1231, 1999, 6192, 6960, 7423, 8191]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen003.prices[3]) (cert_member ScalarArchive.ScalarThirteen003.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen011.prices[1]) (cert_member ScalarArchive.ScalarThirteen011.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen010.prices[1]) (cert_member ScalarArchive.ScalarThirteen010.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen010.prices[7]) (cert_member ScalarArchive.ScalarThirteen010.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[10510, 10766, 11713, 11969, 12606, 12862, 13809, 14065]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen003.prices[5]) (cert_member ScalarArchive.ScalarThirteen003.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen003.prices[7]) (cert_member ScalarArchive.ScalarThirteen003.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen004.prices[1]) (cert_member ScalarArchive.ScalarThirteen004.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen004.prices[3]) (cert_member ScalarArchive.ScalarThirteen004.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_16 (b:ℕ) (mem:b∈[18750, 19006, 19953, 20209, 20750, 21006, 21953, 22209]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen004.prices[5]) (cert_member ScalarArchive.ScalarThirteen004.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen004.prices[7]) (cert_member ScalarArchive.ScalarThirteen004.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen005.prices[1]) (cert_member ScalarArchive.ScalarThirteen005.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen005.prices[3]) (cert_member ScalarArchive.ScalarThirteen005.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_24 (b:ℕ) (mem:b∈[24624, 25392, 25855, 26623, 30720, 31488, 31951, 32719]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen005.prices[5]) (cert_member ScalarArchive.ScalarThirteen005.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen005.prices[7]) (cert_member ScalarArchive.ScalarThirteen005.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen006.prices[1]) (cert_member ScalarArchive.ScalarThirteen006.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen006.prices[3]) (cert_member ScalarArchive.ScalarThirteen006.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_32 (b:ℕ) (mem:b∈[33228, 33484, 34051, 34307, 39420, 39676, 40243, 40499]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen006.prices[5]) (cert_member ScalarArchive.ScalarThirteen006.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen006.prices[7]) (cert_member ScalarArchive.ScalarThirteen006.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen007.prices[1]) (cert_member ScalarArchive.ScalarThirteen007.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen007.prices[3]) (cert_member ScalarArchive.ScalarThirteen007.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_40 (b:ℕ) (mem:b∈[43202, 43970, 44045, 44813, 45298, 46066, 46141, 46909]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen007.prices[5]) (cert_member ScalarArchive.ScalarThirteen007.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen007.prices[7]) (cert_member ScalarArchive.ScalarThirteen007.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen008.prices[1]) (cert_member ScalarArchive.ScalarThirteen008.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen008.prices[3]) (cert_member ScalarArchive.ScalarThirteen008.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_48 (b:ℕ) (mem:b∈[51442, 52210, 52285, 53053, 53442, 54210, 54285, 55053]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen008.prices[5]) (cert_member ScalarArchive.ScalarThirteen008.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen008.prices[7]) (cert_member ScalarArchive.ScalarThirteen008.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen009.prices[1]) (cert_member ScalarArchive.ScalarThirteen009.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen009.prices[3]) (cert_member ScalarArchive.ScalarThirteen009.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_56 (b:ℕ) (mem:b∈[57852, 58108, 58675, 58931, 63948, 64204, 64771, 65027]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen009.prices[5]) (cert_member ScalarArchive.ScalarThirteen009.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen009.prices[7]) (cert_member ScalarArchive.ScalarThirteen009.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen010.prices[3]) (cert_member ScalarArchive.ScalarThirteen010.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen010.prices[5]) (cert_member ScalarArchive.ScalarThirteen010.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 768, 1231, 1999, 6192, 6960, 7423, 8191] ∨ b∈[10510, 10766, 11713, 11969, 12606, 12862, 13809, 14065] ∨ b∈[18750, 19006, 19953, 20209, 20750, 21006, 21953, 22209] ∨ b∈[24624, 25392, 25855, 26623, 30720, 31488, 31951, 32719] ∨ b∈[33228, 33484, 34051, 34307, 39420, 39676, 40243, 40499] ∨ b∈[43202, 43970, 44045, 44813, 45298, 46066, 46141, 46909] ∨ b∈[51442, 52210, 52285, 53053, 53442, 54210, 54285, 55053] ∨ b∈[57852, 58108, 58675, 58931, 63948, 64204, 64771, 65027] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify12_0 b e
  · exact classify12_8 b e
  · exact classify12_16 b e
  · exact classify12_24 b e
  · exact classify12_32 b e
  · exact classify12_40 b e
  · exact classify12_48 b e
  · exact classify12_56 b e

end Binary57.LocalPrices.FamilyThirteen00
