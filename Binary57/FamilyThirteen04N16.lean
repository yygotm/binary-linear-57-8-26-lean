import Binary57.FamilyThirteen04Index
import Binary57.ScalarThirteen053
namespace Binary57.LocalPrices.FamilyThirteen04
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(42033,27)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 3101, 42033, 43052]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen053.prices[2]) (cert_member ScalarArchive.ScalarThirteen053.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen053.prices[4]) (cert_member ScalarArchive.ScalarThirteen053.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 3101, 42033, 43052] := by decide +kernel
  rcases cover b mem with e
  · exact classify16_0 b e

end Binary57.LocalPrices.FamilyThirteen04
