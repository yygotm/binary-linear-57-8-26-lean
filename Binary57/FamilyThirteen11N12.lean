import Binary57.FamilyThirteen11Index
import Binary57.ScalarThirteen075
import Binary57.ScalarThirteen076
namespace Binary57.LocalPrices.FamilyThirteen11
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,16), (2310,17), (9876,25), (12178,19), (54912,18), (57222,17), (61460,20), (63762,19)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 2310, 9876, 12178, 20525, 22827, 30393, 32703]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen075.prices[1]) (cert_member ScalarArchive.ScalarThirteen075.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen075.prices[5]) (cert_member ScalarArchive.ScalarThirteen075.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen076.prices[7]) (cert_member ScalarArchive.ScalarThirteen076.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen076.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen075.prices[3]) (cert_member ScalarArchive.ScalarThirteen075.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[34477, 36779, 41017, 43327, 54912, 57222, 61460, 63762]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen075.prices[7]) (cert_member ScalarArchive.ScalarThirteen075.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen076.prices[1]) (cert_member ScalarArchive.ScalarThirteen076.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen076.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen076.prices[3]) (cert_member ScalarArchive.ScalarThirteen076.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen076.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen076.prices[5]) (cert_member ScalarArchive.ScalarThirteen076.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen076.checked) (by decide +kernel) (by decide +kernel)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2310, 9876, 12178, 20525, 22827, 30393, 32703] ∨ b∈[34477, 36779, 41017, 43327, 54912, 57222, 61460, 63762] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyThirteen11
