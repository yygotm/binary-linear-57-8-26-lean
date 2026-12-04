import Binary57.FamilyEleven02Index
import Binary57.ScalarEleven048
import Binary57.ScalarEleven049
import Binary57.ScalarEleven050
namespace Binary57.LocalPrices.FamilyEleven02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors18 : List (ℕ × ℤ) := [(47281,18)]
def lower18 (b:ℕ):ℤ:=((survivors18.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive18 : ∀ b∈data.masks,lower18 b≤data.budget 18→b∈survivors18.map Prod.fst :=
  by decide +kernel

private theorem classify18_0 (b:ℕ) (mem:b∈[0, 340, 748, 952, 16425, 16765, 17093, 17297]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven048.prices[6]) (cert_member ScalarArchive.ScalarEleven048.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven049.prices[3]) (cert_member ScalarArchive.ScalarEleven049.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven050.prices[5]) (cert_member ScalarArchive.ScalarEleven050.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven050.prices[6]) (cert_member ScalarArchive.ScalarEleven050.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven048.prices[7]) (cert_member ScalarArchive.ScalarEleven048.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven049.prices[0]) (cert_member ScalarArchive.ScalarEleven049.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven049.prices[1]) (cert_member ScalarArchive.ScalarEleven049.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven049.prices[2]) (cert_member ScalarArchive.ScalarEleven049.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven049.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_8 (b:ℕ) (mem:b∈[47281, 47589, 47709, 47881, 63640, 63948, 64116, 64288]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven049.prices[5]) (cert_member ScalarArchive.ScalarEleven049.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven049.prices[6]) (cert_member ScalarArchive.ScalarEleven049.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven049.prices[7]) (cert_member ScalarArchive.ScalarEleven049.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven050.prices[0]) (cert_member ScalarArchive.ScalarEleven050.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven050.prices[1]) (cert_member ScalarArchive.ScalarEleven050.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven050.prices[2]) (cert_member ScalarArchive.ScalarEleven050.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven050.prices[3]) (cert_member ScalarArchive.ScalarEleven050.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven050.prices[4]) (cert_member ScalarArchive.ScalarEleven050.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven050.checked) (by decide +kernel) (by decide +kernel)

theorem classify18 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 18 b (lower18 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 340, 748, 952, 16425, 16765, 17093, 17297] ∨ b∈[47281, 47589, 47709, 47881, 63640, 63948, 64116, 64288] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify18_0 b e
  · exact classify18_8 b e

end Binary57.LocalPrices.FamilyEleven02
