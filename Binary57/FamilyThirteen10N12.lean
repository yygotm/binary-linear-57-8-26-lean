import Binary57.FamilyThirteen10Index
import Binary57.ScalarThirteen071
import Binary57.ScalarThirteen072
import Binary57.ScalarThirteen073
namespace Binary57.LocalPrices.FamilyThirteen10
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,17), (20492,20), (25474,18), (39506,22), (43484,25), (51806,25), (63952,22)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 7229, 12211, 13198, 19505, 20492, 25474, 32703]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen071.prices[6]) (cert_member ScalarArchive.ScalarThirteen071.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen071.prices[7]) (cert_member ScalarArchive.ScalarThirteen071.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen072.prices[1]) (cert_member ScalarArchive.ScalarThirteen072.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen072.prices[3]) (cert_member ScalarArchive.ScalarThirteen072.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[34415, 39506, 43484, 46561, 51806, 54883, 58861, 63952]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen072.prices[5]) (cert_member ScalarArchive.ScalarThirteen072.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen072.prices[7]) (cert_member ScalarArchive.ScalarThirteen072.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen073.prices[1]) (cert_member ScalarArchive.ScalarThirteen073.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen073.prices[3]) (cert_member ScalarArchive.ScalarThirteen073.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen073.checked) (by decide +kernel) (by decide +kernel)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 7229, 12211, 13198, 19505, 20492, 25474, 32703] ∨ b∈[34415, 39506, 43484, 46561, 51806, 54883, 58861, 63952] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyThirteen10
