import Binary57.FamilyThirteen11Index
import Binary57.ScalarThirteen077
namespace Binary57.LocalPrices.FamilyThirteen11
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := []
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 2310, 9876, 12178, 20525, 22827, 30393, 32703]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen077.prices[0]) (cert_member ScalarArchive.ScalarThirteen077.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen077.prices[1]) (cert_member ScalarArchive.ScalarThirteen077.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen077.prices[2]) (cert_member ScalarArchive.ScalarThirteen077.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen077.prices[3]) (cert_member ScalarArchive.ScalarThirteen077.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen077.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[34477, 36779, 41017, 43327, 54912, 57222, 61460, 63762]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen077.prices[4]) (cert_member ScalarArchive.ScalarThirteen077.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen077.prices[5]) (cert_member ScalarArchive.ScalarThirteen077.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen077.prices[6]) (cert_member ScalarArchive.ScalarThirteen077.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen077.prices[7]) (cert_member ScalarArchive.ScalarThirteen077.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2310, 9876, 12178, 20525, 22827, 30393, 32703] ∨ b∈[34477, 36779, 41017, 43327, 54912, 57222, 61460, 63762] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify16_0 b e
  · exact classify16_8 b e

end Binary57.LocalPrices.FamilyThirteen11
