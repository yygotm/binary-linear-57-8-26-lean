import Binary57.FamilyEleven02Index
import Binary57.ScalarEleven041
import Binary57.ScalarEleven042
import Binary57.ScalarEleven043
import Binary57.ScalarEleven044
import Binary57.ScalarEleven045
namespace Binary57.LocalPrices.FamilyEleven02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors10 : List (ℕ × ℤ) := [(340,24), (748,24), (952,24), (16765,24), (17093,20), (17297,24), (47281,28), (47589,24), (47709,26), (47881,24), (63640,22), (63948,24), (64116,20), (64288,24)]
def lower10 (b:ℕ):ℤ:=((survivors10.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive10 : ∀ b∈data.masks,lower10 b≤data.budget 10→b∈survivors10.map Prod.fst :=
  by decide +kernel

private theorem classify10_0 (b:ℕ) (mem:b∈[0, 340, 748, 952, 16425, 16765, 17093, 17297]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven041.prices[7]) (cert_member ScalarArchive.ScalarEleven041.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven043.prices[0]) (cert_member ScalarArchive.ScalarEleven043.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven045.prices[2]) (cert_member ScalarArchive.ScalarEleven045.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven045.prices[4]) (cert_member ScalarArchive.ScalarEleven045.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven042.prices[0]) (cert_member ScalarArchive.ScalarEleven042.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven042.prices[2]) (cert_member ScalarArchive.ScalarEleven042.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven042.prices[4]) (cert_member ScalarArchive.ScalarEleven042.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven042.prices[6]) (cert_member ScalarArchive.ScalarEleven042.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven042.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_8 (b:ℕ) (mem:b∈[47281, 47589, 47709, 47881, 63640, 63948, 64116, 64288]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven043.prices[2]) (cert_member ScalarArchive.ScalarEleven043.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven043.prices[4]) (cert_member ScalarArchive.ScalarEleven043.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven043.prices[6]) (cert_member ScalarArchive.ScalarEleven043.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven044.prices[0]) (cert_member ScalarArchive.ScalarEleven044.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven044.prices[2]) (cert_member ScalarArchive.ScalarEleven044.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven044.prices[4]) (cert_member ScalarArchive.ScalarEleven044.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven044.prices[6]) (cert_member ScalarArchive.ScalarEleven044.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven045.prices[0]) (cert_member ScalarArchive.ScalarEleven045.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven045.checked) (by decide +kernel) (by decide +kernel)

theorem classify10 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 10 b (lower10 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 340, 748, 952, 16425, 16765, 17093, 17297] ∨ b∈[47281, 47589, 47709, 47881, 63640, 63948, 64116, 64288] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify10_0 b e
  · exact classify10_8 b e

end Binary57.LocalPrices.FamilyEleven02
