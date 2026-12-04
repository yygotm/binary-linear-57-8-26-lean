import Binary57.FamilyThirteen05Index
import Binary57.ScalarThirteen053
import Binary57.ScalarThirteen054
import Binary57.ScalarThirteen055
namespace Binary57.LocalPrices.FamilyThirteen05
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,16), (340,20), (680,20), (1020,20), (62620,26), (62920,20), (63328,20)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 340, 680, 1020, 17453, 17785, 18053, 18385]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen053.prices[6]) (cert_member ScalarArchive.ScalarThirteen053.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen054.prices[2]) (cert_member ScalarArchive.ScalarThirteen054.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen055.prices[3]) (cert_member ScalarArchive.ScalarThirteen055.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen054.prices[0]) (cert_member ScalarArchive.ScalarThirteen054.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[45233, 45541, 45593, 45901, 62620, 62920, 63028, 63328]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen054.prices[4]) (cert_member ScalarArchive.ScalarThirteen054.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen054.prices[6]) (cert_member ScalarArchive.ScalarThirteen054.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen054.prices[7]) (cert_member ScalarArchive.ScalarThirteen054.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen055.prices[1]) (cert_member ScalarArchive.ScalarThirteen055.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen055.checked) (by decide +kernel) (by decide +kernel)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 340, 680, 1020, 17453, 17785, 18053, 18385] ∨ b∈[45233, 45541, 45593, 45901, 62620, 62920, 63028, 63328] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyThirteen05
