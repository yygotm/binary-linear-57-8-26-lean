import Binary57.FamilyEleven08Index
import Binary57.ScalarEleven110
import Binary57.ScalarEleven111
import Binary57.ScalarEleven112
import Binary57.ScalarEleven113
namespace Binary57.LocalPrices.FamilyEleven08
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,11), (2310,14), (9546,14), (11340,19), (20719,16), (31907,26), (34739,18), (41721,18), (44031,14), (56922,17), (64272,18)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 2310, 9546, 11340, 20719, 23017, 30117, 31907]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven110.prices[6]) (cert_member ScalarArchive.ScalarEleven110.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven110.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven111.prices[5]) (cert_member ScalarArchive.ScalarEleven111.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven111.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven113.prices[7]) (cert_member ScalarArchive.ScalarEleven113.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven113.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven111.prices[0]) (cert_member ScalarArchive.ScalarEleven111.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven111.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven111.prices[2]) (cert_member ScalarArchive.ScalarEleven111.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven111.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven111.prices[3]) (cert_member ScalarArchive.ScalarEleven111.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven111.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven111.prices[6]) (cert_member ScalarArchive.ScalarEleven111.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven111.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven112.prices[0]) (cert_member ScalarArchive.ScalarEleven112.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven112.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[34739, 36533, 41721, 44031, 55132, 56922, 61974, 64272]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven112.prices[2]) (cert_member ScalarArchive.ScalarEleven112.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven112.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven112.prices[3]) (cert_member ScalarArchive.ScalarEleven112.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven112.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven112.prices[5]) (cert_member ScalarArchive.ScalarEleven112.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven112.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven112.prices[7]) (cert_member ScalarArchive.ScalarEleven112.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven112.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven113.prices[0]) (cert_member ScalarArchive.ScalarEleven113.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven113.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven113.prices[2]) (cert_member ScalarArchive.ScalarEleven113.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven113.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven113.prices[3]) (cert_member ScalarArchive.ScalarEleven113.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven113.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven113.prices[5]) (cert_member ScalarArchive.ScalarEleven113.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven113.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2310, 9546, 11340, 20719, 23017, 30117, 31907] ∨ b∈[34739, 36533, 41721, 44031, 55132, 56922, 61974, 64272] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyEleven08
