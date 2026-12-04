import Binary57.FamilyThirteen01Index
import Binary57.ScalarThirteen017
import Binary57.ScalarThirteen018
import Binary57.ScalarThirteen019
import Binary57.ScalarThirteen020
import Binary57.ScalarThirteen021
import Binary57.ScalarThirteen022
import Binary57.ScalarThirteen023
import Binary57.ScalarThirteen024
import Binary57.ScalarThirteen025
namespace Binary57.LocalPrices.FamilyThirteen01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,14), (768,16), (6144,16), (6912,16), (8272,16), (9040,15), (14416,15), (15184,20), (16480,16), (17248,15), (22624,15), (23392,20), (24624,13), (25392,14), (30768,14), (31536,18), (35136,20), (35392,14), (37184,14), (37440,20), (43280,12), (43536,19), (45328,19), (45584,14), (51488,14), (51744,19), (53536,19), (53792,12), (59760,18), (60016,16), (61808,16), (62064,18)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 768, 1231, 1999, 6144, 6912, 7375, 8143]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen017.prices[3]) (cert_member ScalarArchive.ScalarThirteen017.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen024.prices[5]) (cert_member ScalarArchive.ScalarThirteen024.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen023.prices[5]) (cert_member ScalarArchive.ScalarThirteen023.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen024.prices[3]) (cert_member ScalarArchive.ScalarThirteen024.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[8272, 9040, 9375, 10143, 14416, 15184, 15519, 16287]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen024.prices[7]) (cert_member ScalarArchive.ScalarThirteen024.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen025.prices[1]) (cert_member ScalarArchive.ScalarThirteen025.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen017.prices[5]) (cert_member ScalarArchive.ScalarThirteen017.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen017.prices[7]) (cert_member ScalarArchive.ScalarThirteen017.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_16 (b:ℕ) (mem:b∈[16480, 17248, 17583, 18351, 22624, 23392, 23727, 24495]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen018.prices[1]) (cert_member ScalarArchive.ScalarThirteen018.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen018.prices[3]) (cert_member ScalarArchive.ScalarThirteen018.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen018.prices[5]) (cert_member ScalarArchive.ScalarThirteen018.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen018.prices[7]) (cert_member ScalarArchive.ScalarThirteen018.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_24 (b:ℕ) (mem:b∈[24624, 25392, 25855, 26623, 30768, 31536, 31999, 32767]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen019.prices[1]) (cert_member ScalarArchive.ScalarThirteen019.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen019.prices[3]) (cert_member ScalarArchive.ScalarThirteen019.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen019.prices[5]) (cert_member ScalarArchive.ScalarThirteen019.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen019.prices[7]) (cert_member ScalarArchive.ScalarThirteen019.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_32 (b:ℕ) (mem:b∈[35136, 35392, 36239, 36495, 37184, 37440, 38287, 38543]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen020.prices[1]) (cert_member ScalarArchive.ScalarThirteen020.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen020.prices[3]) (cert_member ScalarArchive.ScalarThirteen020.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen020.prices[5]) (cert_member ScalarArchive.ScalarThirteen020.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen020.prices[7]) (cert_member ScalarArchive.ScalarThirteen020.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_40 (b:ℕ) (mem:b∈[43280, 43536, 44511, 44767, 45328, 45584, 46559, 46815]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen021.prices[1]) (cert_member ScalarArchive.ScalarThirteen021.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen021.prices[3]) (cert_member ScalarArchive.ScalarThirteen021.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen021.prices[5]) (cert_member ScalarArchive.ScalarThirteen021.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen021.prices[7]) (cert_member ScalarArchive.ScalarThirteen021.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_48 (b:ℕ) (mem:b∈[51488, 51744, 52719, 52975, 53536, 53792, 54767, 55023]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen022.prices[1]) (cert_member ScalarArchive.ScalarThirteen022.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen022.prices[3]) (cert_member ScalarArchive.ScalarThirteen022.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen022.prices[5]) (cert_member ScalarArchive.ScalarThirteen022.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen022.prices[7]) (cert_member ScalarArchive.ScalarThirteen022.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_56 (b:ℕ) (mem:b∈[59760, 60016, 60863, 61119, 61808, 62064, 62911, 63167]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen023.prices[1]) (cert_member ScalarArchive.ScalarThirteen023.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen023.prices[3]) (cert_member ScalarArchive.ScalarThirteen023.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen023.prices[7]) (cert_member ScalarArchive.ScalarThirteen023.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen024.prices[1]) (cert_member ScalarArchive.ScalarThirteen024.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 768, 1231, 1999, 6144, 6912, 7375, 8143] ∨ b∈[8272, 9040, 9375, 10143, 14416, 15184, 15519, 16287] ∨ b∈[16480, 17248, 17583, 18351, 22624, 23392, 23727, 24495] ∨ b∈[24624, 25392, 25855, 26623, 30768, 31536, 31999, 32767] ∨ b∈[35136, 35392, 36239, 36495, 37184, 37440, 38287, 38543] ∨ b∈[43280, 43536, 44511, 44767, 45328, 45584, 46559, 46815] ∨ b∈[51488, 51744, 52719, 52975, 53536, 53792, 54767, 55023] ∨ b∈[59760, 60016, 60863, 61119, 61808, 62064, 62911, 63167] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify12_0 b e
  · exact classify12_8 b e
  · exact classify12_16 b e
  · exact classify12_24 b e
  · exact classify12_32 b e
  · exact classify12_40 b e
  · exact classify12_48 b e
  · exact classify12_56 b e

end Binary57.LocalPrices.FamilyThirteen01
