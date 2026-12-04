import Binary57.FamilyEleven08Index
import Binary57.ScalarEleven114
import Binary57.ScalarEleven115
import Binary57.ScalarEleven116
namespace Binary57.LocalPrices.FamilyEleven08
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors18 : List (ℕ × ℤ) := [(11340,14), (31907,18), (41721,14)]
def lower18 (b:ℕ):ℤ:=((survivors18.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive18 : ∀ b∈data.masks,lower18 b≤data.budget 18→b∈survivors18.map Prod.fst :=
  by decide +kernel

private theorem classify18_0 (b:ℕ) (mem:b∈[0, 2310, 9546, 11340, 20719, 23017, 30117, 31907]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven114.prices[0]) (cert_member ScalarArchive.ScalarEleven114.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven114.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven114.prices[5]) (cert_member ScalarArchive.ScalarEleven114.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven114.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven116.prices[2]) (cert_member ScalarArchive.ScalarEleven116.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven116.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven114.prices[2]) (cert_member ScalarArchive.ScalarEleven114.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven114.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven114.prices[3]) (cert_member ScalarArchive.ScalarEleven114.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven114.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven114.prices[4]) (cert_member ScalarArchive.ScalarEleven114.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven114.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven114.prices[6]) (cert_member ScalarArchive.ScalarEleven114.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven114.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven115.prices[0]) (cert_member ScalarArchive.ScalarEleven115.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven115.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_8 (b:ℕ) (mem:b∈[34739, 36533, 41721, 44031, 55132, 56922, 61974, 64272]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven115.prices[1]) (cert_member ScalarArchive.ScalarEleven115.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven115.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven115.prices[2]) (cert_member ScalarArchive.ScalarEleven115.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven115.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven115.prices[4]) (cert_member ScalarArchive.ScalarEleven115.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven115.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven115.prices[5]) (cert_member ScalarArchive.ScalarEleven115.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven115.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven115.prices[6]) (cert_member ScalarArchive.ScalarEleven115.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven115.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven115.prices[7]) (cert_member ScalarArchive.ScalarEleven115.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven115.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven116.prices[0]) (cert_member ScalarArchive.ScalarEleven116.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven116.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven116.prices[1]) (cert_member ScalarArchive.ScalarEleven116.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven116.checked) (by decide +kernel) (by decide +kernel)

theorem classify18 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 18 b (lower18 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2310, 9546, 11340, 20719, 23017, 30117, 31907] ∨ b∈[34739, 36533, 41721, 44031, 55132, 56922, 61974, 64272] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify18_0 b e
  · exact classify18_8 b e

end Binary57.LocalPrices.FamilyEleven08
