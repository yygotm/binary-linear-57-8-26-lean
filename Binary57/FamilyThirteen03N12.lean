import Binary57.FamilyThirteen03Index
import Binary57.ScalarThirteen000
import Binary57.ScalarThirteen001
namespace Binary57.LocalPrices.FamilyThirteen03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,20), (128,22), (5418,18), (5546,24), (61258,20), (64224,20)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 128, 2327, 2455, 5418, 5546, 7229, 7357]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen000.prices[1]) (cert_member ScalarArchive.ScalarThirteen000.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen000.prices[3]) (cert_member ScalarArchive.ScalarThirteen000.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen000.prices[5]) (cert_member ScalarArchive.ScalarThirteen000.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen000.prices[7]) (cert_member ScalarArchive.ScalarThirteen000.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[58973, 59101, 61258, 61386, 62327, 62455, 64096, 64224]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen001.prices[1]) (cert_member ScalarArchive.ScalarThirteen001.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen001.prices[2]) (cert_member ScalarArchive.ScalarThirteen001.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen001.prices[3]) (cert_member ScalarArchive.ScalarThirteen001.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen001.prices[5]) (cert_member ScalarArchive.ScalarThirteen001.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen001.checked) (by decide +kernel) (by decide +kernel)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 128, 2327, 2455, 5418, 5546, 7229, 7357] ∨ b∈[58973, 59101, 61258, 61386, 62327, 62455, 64096, 64224] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyThirteen03
