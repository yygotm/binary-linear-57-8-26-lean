import Binary57.FamilyNine01Index
import Binary57.ScalarNine006
import Binary57.ScalarNine007
import Binary57.ScalarNine008
import Binary57.ScalarNine009
import Binary57.ScalarNine010
import Binary57.ScalarNine011
import Binary57.ScalarNine012
import Binary57.ScalarNine013
import Binary57.ScalarNine014
namespace Binary57.LocalPrices.FamilyNine01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(10527,12), (10799,15), (11739,16), (12011,19), (12591,20), (12831,15), (13803,20), (14043,19), (18735,15), (18975,20), (19947,19), (20187,20), (20767,15), (21039,12), (21979,19), (22251,16), (41355,20), (41659,20), (42319,19), (42623,18), (47547,18), (47755,16), (48511,18), (48719,20), (49595,20), (49803,20), (50559,18), (50767,19), (55691,16), (55995,18), (56655,20), (56959,18)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 816, 1220, 2036, 6192, 6912, 7412, 8132]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[10527, 10799, 11739, 12011, 12591, 12831, 13803, 14043]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine006.prices[5]) (cert_member ScalarArchive.ScalarNine006.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine006.prices[7]) (cert_member ScalarArchive.ScalarNine006.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine007.prices[1]) (cert_member ScalarArchive.ScalarNine007.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine007.prices[3]) (cert_member ScalarArchive.ScalarNine007.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine007.prices[5]) (cert_member ScalarArchive.ScalarNine007.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine007.prices[7]) (cert_member ScalarArchive.ScalarNine007.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine008.prices[1]) (cert_member ScalarArchive.ScalarNine008.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine008.prices[3]) (cert_member ScalarArchive.ScalarNine008.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine008.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_16 (b:ℕ) (mem:b∈[18735, 18975, 19947, 20187, 20767, 21039, 21979, 22251]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine008.prices[5]) (cert_member ScalarArchive.ScalarNine008.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine008.prices[7]) (cert_member ScalarArchive.ScalarNine008.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine009.prices[1]) (cert_member ScalarArchive.ScalarNine009.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine009.prices[3]) (cert_member ScalarArchive.ScalarNine009.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine009.prices[5]) (cert_member ScalarArchive.ScalarNine009.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine009.prices[7]) (cert_member ScalarArchive.ScalarNine009.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine010.prices[1]) (cert_member ScalarArchive.ScalarNine010.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine010.prices[3]) (cert_member ScalarArchive.ScalarNine010.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine010.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_24 (b:ℕ) (mem:b∈[24624, 25344, 25844, 26564, 30720, 31536, 31940, 32756]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_32 (b:ℕ) (mem:b∈[34964, 35748, 35920, 36704, 37028, 37780, 37984, 38736]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_40 (b:ℕ) (mem:b∈[41355, 41659, 42319, 42623, 47547, 47755, 48511, 48719]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine010.prices[5]) (cert_member ScalarArchive.ScalarNine010.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine010.prices[7]) (cert_member ScalarArchive.ScalarNine010.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine011.prices[1]) (cert_member ScalarArchive.ScalarNine011.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine011.prices[3]) (cert_member ScalarArchive.ScalarNine011.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine011.prices[5]) (cert_member ScalarArchive.ScalarNine011.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine011.prices[7]) (cert_member ScalarArchive.ScalarNine011.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine012.prices[1]) (cert_member ScalarArchive.ScalarNine012.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine012.prices[3]) (cert_member ScalarArchive.ScalarNine012.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine012.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_48 (b:ℕ) (mem:b∈[49595, 49803, 50559, 50767, 55691, 55995, 56655, 56959]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine012.prices[5]) (cert_member ScalarArchive.ScalarNine012.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine012.prices[7]) (cert_member ScalarArchive.ScalarNine012.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine013.prices[1]) (cert_member ScalarArchive.ScalarNine013.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine013.prices[3]) (cert_member ScalarArchive.ScalarNine013.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine013.prices[5]) (cert_member ScalarArchive.ScalarNine013.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine013.prices[7]) (cert_member ScalarArchive.ScalarNine013.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine014.prices[1]) (cert_member ScalarArchive.ScalarNine014.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine014.prices[3]) (cert_member ScalarArchive.ScalarNine014.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine014.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_56 (b:ℕ) (mem:b∈[59556, 60308, 60512, 61264, 61588, 62372, 62544, 63328]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 816, 1220, 2036, 6192, 6912, 7412, 8132] ∨ b∈[10527, 10799, 11739, 12011, 12591, 12831, 13803, 14043] ∨ b∈[18735, 18975, 19947, 20187, 20767, 21039, 21979, 22251] ∨ b∈[24624, 25344, 25844, 26564, 30720, 31536, 31940, 32756] ∨ b∈[34964, 35748, 35920, 36704, 37028, 37780, 37984, 38736] ∨ b∈[41355, 41659, 42319, 42623, 47547, 47755, 48511, 48719] ∨ b∈[49595, 49803, 50559, 50767, 55691, 55995, 56655, 56959] ∨ b∈[59556, 60308, 60512, 61264, 61588, 62372, 62544, 63328] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify12_0 b e
  · exact classify12_8 b e
  · exact classify12_16 b e
  · exact classify12_24 b e
  · exact classify12_32 b e
  · exact classify12_40 b e
  · exact classify12_48 b e
  · exact classify12_56 b e

end Binary57.LocalPrices.FamilyNine01
