import Binary57.FamilyThirteen10Index
import Binary57.ScalarThirteen073
import Binary57.ScalarThirteen074
namespace Binary57.LocalPrices.FamilyThirteen10
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(12211,16), (19505,16), (34415,17), (54883,21)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 7229, 12211, 13198, 19505, 20492, 25474, 32703]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen074.prices[7]) (cert_member ScalarArchive.ScalarThirteen074.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen073.prices[5]) (cert_member ScalarArchive.ScalarThirteen073.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen073.prices[7]) (cert_member ScalarArchive.ScalarThirteen073.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen074.prices[0]) (cert_member ScalarArchive.ScalarThirteen074.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen074.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[34415, 39506, 43484, 46561, 51806, 54883, 58861, 63952]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen074.prices[2]) (cert_member ScalarArchive.ScalarThirteen074.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen074.prices[3]) (cert_member ScalarArchive.ScalarThirteen074.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen074.prices[5]) (cert_member ScalarArchive.ScalarThirteen074.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen074.prices[6]) (cert_member ScalarArchive.ScalarThirteen074.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 7229, 12211, 13198, 19505, 20492, 25474, 32703] ∨ b∈[34415, 39506, 43484, 46561, 51806, 54883, 58861, 63952] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify16_0 b e
  · exact classify16_8 b e

end Binary57.LocalPrices.FamilyThirteen10
