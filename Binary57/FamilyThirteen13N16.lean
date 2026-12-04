import Binary57.FamilyThirteen13Index
import Binary57.ScalarThirteen083
import Binary57.ScalarThirteen084
namespace Binary57.LocalPrices.FamilyThirteen13
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := []
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 1158, 7163, 8061, 11148, 12042, 12407, 13553]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen084.prices[0]) (cert_member ScalarArchive.ScalarThirteen084.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen084.prices[1]) (cert_member ScalarArchive.ScalarThirteen084.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen083.prices[2]) (cert_member ScalarArchive.ScalarThirteen083.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen083.prices[3]) (cert_member ScalarArchive.ScalarThirteen083.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen083.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[19381, 20275, 20558, 21704, 24633, 25791, 31682, 32580]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen083.prices[4]) (cert_member ScalarArchive.ScalarThirteen083.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen083.prices[5]) (cert_member ScalarArchive.ScalarThirteen083.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen083.prices[6]) (cert_member ScalarArchive.ScalarThirteen083.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen083.prices[7]) (cert_member ScalarArchive.ScalarThirteen083.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 1158, 7163, 8061, 11148, 12042, 12407, 13553] ∨ b∈[19381, 20275, 20558, 21704, 24633, 25791, 31682, 32580] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify16_0 b e
  · exact classify16_8 b e

end Binary57.LocalPrices.FamilyThirteen13
