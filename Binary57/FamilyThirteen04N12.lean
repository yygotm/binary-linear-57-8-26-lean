import Binary57.FamilyThirteen04Index
import Binary57.ScalarThirteen052
import Binary57.ScalarThirteen053
namespace Binary57.LocalPrices.FamilyThirteen04
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,24), (43052,30)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 3101, 42033, 43052]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen052.prices[7]) (cert_member ScalarArchive.ScalarThirteen052.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen053.prices[1]) (cert_member ScalarArchive.ScalarThirteen053.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen053.checked) (by decide +kernel) (by decide +kernel)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 3101, 42033, 43052] := by decide +kernel
  rcases cover b mem with e
  · exact classify12_0 b e

end Binary57.LocalPrices.FamilyThirteen04
