import Binary57.FamilyEleven08Index
import Binary57.ScalarEleven106
import Binary57.ScalarEleven107
import Binary57.ScalarEleven108
import Binary57.ScalarEleven109
import Binary57.ScalarEleven110
namespace Binary57.LocalPrices.FamilyEleven08
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors10 : List (ℕ × ℤ) := [(2310,24), (9546,20), (11340,21), (20719,26), (23017,26), (30117,26), (31907,28), (34739,22), (36533,20), (41721,21), (44031,24), (55132,24), (56922,24), (61974,20), (64272,24)]
def lower10 (b:ℕ):ℤ:=((survivors10.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive10 : ∀ b∈data.masks,lower10 b≤data.budget 10→b∈survivors10.map Prod.fst :=
  by decide +kernel

private theorem classify10_0 (b:ℕ) (mem:b∈[0, 2310, 9546, 11340, 20719, 23017, 30117, 31907]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven106.prices[6]) (cert_member ScalarArchive.ScalarEleven106.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven106.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven107.prices[6]) (cert_member ScalarArchive.ScalarEleven107.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven107.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven110.prices[4]) (cert_member ScalarArchive.ScalarEleven110.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven110.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven107.prices[0]) (cert_member ScalarArchive.ScalarEleven107.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven107.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven107.prices[2]) (cert_member ScalarArchive.ScalarEleven107.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven107.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven107.prices[4]) (cert_member ScalarArchive.ScalarEleven107.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven107.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven108.prices[0]) (cert_member ScalarArchive.ScalarEleven108.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven108.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven108.prices[2]) (cert_member ScalarArchive.ScalarEleven108.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven108.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_8 (b:ℕ) (mem:b∈[34739, 36533, 41721, 44031, 55132, 56922, 61974, 64272]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven108.prices[4]) (cert_member ScalarArchive.ScalarEleven108.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven108.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven108.prices[6]) (cert_member ScalarArchive.ScalarEleven108.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven108.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven109.prices[0]) (cert_member ScalarArchive.ScalarEleven109.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven109.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven109.prices[2]) (cert_member ScalarArchive.ScalarEleven109.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven109.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven109.prices[4]) (cert_member ScalarArchive.ScalarEleven109.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven109.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven109.prices[6]) (cert_member ScalarArchive.ScalarEleven109.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven109.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven110.prices[0]) (cert_member ScalarArchive.ScalarEleven110.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven110.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven110.prices[2]) (cert_member ScalarArchive.ScalarEleven110.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven110.checked) (by decide +kernel) (by decide +kernel)

theorem classify10 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 10 b (lower10 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2310, 9546, 11340, 20719, 23017, 30117, 31907] ∨ b∈[34739, 36533, 41721, 44031, 55132, 56922, 61974, 64272] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify10_0 b e
  · exact classify10_8 b e

end Binary57.LocalPrices.FamilyEleven08
