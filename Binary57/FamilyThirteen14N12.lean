import Binary57.FamilyThirteen14Index
import Binary57.ScalarThirteen084
import Binary57.ScalarThirteen085
import Binary57.ScalarThirteen086
namespace Binary57.LocalPrices.FamilyThirteen14
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,17), (2266,20), (5912,26), (8130,20), (9546,16), (11664,17), (12882,25), (14984,25)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 207, 2069, 2266, 5912, 6103, 7949, 8130]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen084.prices[3]) (cert_member ScalarArchive.ScalarThirteen084.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen085.prices[3]) (cert_member ScalarArchive.ScalarThirteen085.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen085.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen085.prices[5]) (cert_member ScalarArchive.ScalarThirteen085.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen085.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen085.prices[7]) (cert_member ScalarArchive.ScalarThirteen085.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen085.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_8 (b:ℕ) (mem:b∈[9546, 9605, 11615, 11664, 12882, 12957, 14919, 14984]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen086.prices[1]) (cert_member ScalarArchive.ScalarThirteen086.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen086.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen084.prices[5]) (cert_member ScalarArchive.ScalarThirteen084.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen084.prices[7]) (cert_member ScalarArchive.ScalarThirteen084.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen085.prices[1]) (cert_member ScalarArchive.ScalarThirteen085.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen085.checked) (by decide +kernel) (by decide +kernel)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 207, 2069, 2266, 5912, 6103, 7949, 8130] ∨ b∈[9546, 9605, 11615, 11664, 12882, 12957, 14919, 14984] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyThirteen14
