import Binary57.FamilyThirteen03Index
import Binary57.ScalarThirteen001
import Binary57.ScalarThirteen002
import Binary57.ScalarThirteen003
namespace Binary57.LocalPrices.FamilyThirteen03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(2327,21), (2455,23), (7229,15), (62327,15)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 128, 2327, 2455, 5418, 5546, 7229, 7357]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen001.prices[7]) (cert_member ScalarArchive.ScalarThirteen001.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen002.prices[1]) (cert_member ScalarArchive.ScalarThirteen002.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen003.prices[0]) (cert_member ScalarArchive.ScalarThirteen003.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen003.prices[1]) (cert_member ScalarArchive.ScalarThirteen003.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen003.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[58973, 59101, 61258, 61386, 62327, 62455, 64096, 64224]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen002.prices[2]) (cert_member ScalarArchive.ScalarThirteen002.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen002.prices[3]) (cert_member ScalarArchive.ScalarThirteen002.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen002.prices[5]) (cert_member ScalarArchive.ScalarThirteen002.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen002.prices[6]) (cert_member ScalarArchive.ScalarThirteen002.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 128, 2327, 2455, 5418, 5546, 7229, 7357] ∨ b∈[58973, 59101, 61258, 61386, 62327, 62455, 64096, 64224] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify16_0 b e
  · exact classify16_8 b e

end Binary57.LocalPrices.FamilyThirteen03
