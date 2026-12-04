import Binary57.FamilyEleven02Index
import Binary57.ScalarEleven045
import Binary57.ScalarEleven046
import Binary57.ScalarEleven047
import Binary57.ScalarEleven048
namespace Binary57.LocalPrices.FamilyEleven02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,11), (340,14), (748,14), (952,14), (16425,18), (47281,26), (63640,19), (63948,14), (64288,14)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 340, 748, 952, 16425, 16765, 17093, 17297]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven045.prices[6]) (cert_member ScalarArchive.ScalarEleven045.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven046.prices[5]) (cert_member ScalarArchive.ScalarEleven046.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven048.prices[3]) (cert_member ScalarArchive.ScalarEleven048.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven048.prices[5]) (cert_member ScalarArchive.ScalarEleven048.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven046.prices[0]) (cert_member ScalarArchive.ScalarEleven046.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven046.prices[1]) (cert_member ScalarArchive.ScalarEleven046.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven046.prices[2]) (cert_member ScalarArchive.ScalarEleven046.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven046.prices[3]) (cert_member ScalarArchive.ScalarEleven046.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven046.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[47281, 47589, 47709, 47881, 63640, 63948, 64116, 64288]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven046.prices[7]) (cert_member ScalarArchive.ScalarEleven046.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven047.prices[0]) (cert_member ScalarArchive.ScalarEleven047.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven047.prices[1]) (cert_member ScalarArchive.ScalarEleven047.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven047.prices[2]) (cert_member ScalarArchive.ScalarEleven047.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven047.prices[4]) (cert_member ScalarArchive.ScalarEleven047.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven047.prices[6]) (cert_member ScalarArchive.ScalarEleven047.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven047.prices[7]) (cert_member ScalarArchive.ScalarEleven047.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven048.prices[1]) (cert_member ScalarArchive.ScalarEleven048.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven048.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 340, 748, 952, 16425, 16765, 17093, 17297] ∨ b∈[47281, 47589, 47709, 47881, 63640, 63948, 64116, 64288] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyEleven02
