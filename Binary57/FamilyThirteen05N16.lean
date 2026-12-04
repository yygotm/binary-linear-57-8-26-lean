import Binary57.FamilyThirteen05Index
import Binary57.ScalarThirteen055
import Binary57.ScalarThirteen056
namespace Binary57.LocalPrices.FamilyThirteen05
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := []
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 340, 680, 1020, 17453, 17785, 18053, 18385]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen055.prices[4]) (cert_member ScalarArchive.ScalarThirteen055.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen055.prices[5]) (cert_member ScalarArchive.ScalarThirteen055.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen055.prices[6]) (cert_member ScalarArchive.ScalarThirteen055.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen055.prices[7]) (cert_member ScalarArchive.ScalarThirteen055.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen055.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[45233, 45541, 45593, 45901, 62620, 62920, 63028, 63328]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen056.prices[0]) (cert_member ScalarArchive.ScalarThirteen056.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen056.prices[1]) (cert_member ScalarArchive.ScalarThirteen056.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen056.prices[2]) (cert_member ScalarArchive.ScalarThirteen056.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen056.prices[3]) (cert_member ScalarArchive.ScalarThirteen056.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 340, 680, 1020, 17453, 17785, 18053, 18385] ∨ b∈[45233, 45541, 45593, 45901, 62620, 62920, 63028, 63328] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify16_0 b e
  · exact classify16_8 b e

end Binary57.LocalPrices.FamilyThirteen05
