import Binary57.FamilyThirteen01Index
import Binary57.ScalarThirteen025
import Binary57.ScalarThirteen026
import Binary57.ScalarThirteen027
import Binary57.ScalarThirteen028
import Binary57.ScalarThirteen029
import Binary57.ScalarThirteen030
import Binary57.ScalarThirteen031
import Binary57.ScalarThirteen032
namespace Binary57.LocalPrices.FamilyThirteen01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(1231,19), (1999,17), (7375,17), (8143,23), (9375,9), (10143,10), (15519,10), (16287,11), (17583,9), (18351,10), (23727,10), (24495,11), (25855,17), (26623,19), (31999,19), (32767,17), (36239,11), (36495,17), (38287,17), (38543,11), (60863,13), (61119,11), (62911,11), (63167,13)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 768, 1231, 1999, 6144, 6912, 7375, 8143]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen025.prices[5]) (cert_member ScalarArchive.ScalarThirteen025.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen026.prices[7]) (cert_member ScalarArchive.ScalarThirteen026.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen031.prices[5]) (cert_member ScalarArchive.ScalarThirteen031.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen031.prices[7]) (cert_member ScalarArchive.ScalarThirteen031.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen031.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[8272, 9040, 9375, 10143, 14416, 15184, 15519, 16287]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen032.prices[1]) (cert_member ScalarArchive.ScalarThirteen032.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen025.prices[3]) (cert_member ScalarArchive.ScalarThirteen025.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen025.prices[7]) (cert_member ScalarArchive.ScalarThirteen025.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen026.prices[1]) (cert_member ScalarArchive.ScalarThirteen026.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen026.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_16 (b:ℕ) (mem:b∈[16480, 17248, 17583, 18351, 22624, 23392, 23727, 24495]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen026.prices[3]) (cert_member ScalarArchive.ScalarThirteen026.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen026.prices[5]) (cert_member ScalarArchive.ScalarThirteen026.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen027.prices[1]) (cert_member ScalarArchive.ScalarThirteen027.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen027.prices[3]) (cert_member ScalarArchive.ScalarThirteen027.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen027.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_24 (b:ℕ) (mem:b∈[24624, 25392, 25855, 26623, 30768, 31536, 31999, 32767]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen027.prices[5]) (cert_member ScalarArchive.ScalarThirteen027.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen027.prices[7]) (cert_member ScalarArchive.ScalarThirteen027.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen028.prices[1]) (cert_member ScalarArchive.ScalarThirteen028.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen028.prices[3]) (cert_member ScalarArchive.ScalarThirteen028.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen028.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_32 (b:ℕ) (mem:b∈[35136, 35392, 36239, 36495, 37184, 37440, 38287, 38543]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen028.prices[5]) (cert_member ScalarArchive.ScalarThirteen028.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen028.prices[7]) (cert_member ScalarArchive.ScalarThirteen028.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen029.prices[1]) (cert_member ScalarArchive.ScalarThirteen029.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen029.prices[3]) (cert_member ScalarArchive.ScalarThirteen029.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen029.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_40 (b:ℕ) (mem:b∈[43280, 43536, 44511, 44767, 45328, 45584, 46559, 46815]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen029.prices[4]) (cert_member ScalarArchive.ScalarThirteen029.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen029.prices[5]) (cert_member ScalarArchive.ScalarThirteen029.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen029.prices[6]) (cert_member ScalarArchive.ScalarThirteen029.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen029.prices[7]) (cert_member ScalarArchive.ScalarThirteen029.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen029.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_48 (b:ℕ) (mem:b∈[51488, 51744, 52719, 52975, 53536, 53792, 54767, 55023]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen030.prices[0]) (cert_member ScalarArchive.ScalarThirteen030.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen030.prices[1]) (cert_member ScalarArchive.ScalarThirteen030.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen030.prices[2]) (cert_member ScalarArchive.ScalarThirteen030.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen030.prices[3]) (cert_member ScalarArchive.ScalarThirteen030.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen030.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_56 (b:ℕ) (mem:b∈[59760, 60016, 60863, 61119, 61808, 62064, 62911, 63167]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen030.prices[5]) (cert_member ScalarArchive.ScalarThirteen030.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen030.prices[7]) (cert_member ScalarArchive.ScalarThirteen030.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen031.prices[1]) (cert_member ScalarArchive.ScalarThirteen031.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen031.prices[3]) (cert_member ScalarArchive.ScalarThirteen031.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen031.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 768, 1231, 1999, 6144, 6912, 7375, 8143] ∨ b∈[8272, 9040, 9375, 10143, 14416, 15184, 15519, 16287] ∨ b∈[16480, 17248, 17583, 18351, 22624, 23392, 23727, 24495] ∨ b∈[24624, 25392, 25855, 26623, 30768, 31536, 31999, 32767] ∨ b∈[35136, 35392, 36239, 36495, 37184, 37440, 38287, 38543] ∨ b∈[43280, 43536, 44511, 44767, 45328, 45584, 46559, 46815] ∨ b∈[51488, 51744, 52719, 52975, 53536, 53792, 54767, 55023] ∨ b∈[59760, 60016, 60863, 61119, 61808, 62064, 62911, 63167] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify16_0 b e
  · exact classify16_8 b e
  · exact classify16_16 b e
  · exact classify16_24 b e
  · exact classify16_32 b e
  · exact classify16_40 b e
  · exact classify16_48 b e
  · exact classify16_56 b e

end Binary57.LocalPrices.FamilyThirteen01
