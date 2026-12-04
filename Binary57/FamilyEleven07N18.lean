import Binary57.FamilyEleven07Index
import Binary57.ScalarEleven104
import Binary57.ScalarEleven105
import Binary57.ScalarEleven106
namespace Binary57.LocalPrices.FamilyEleven07
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors18 : List (ℕ × ℤ) := [(30850,14), (46845,14), (62160,18)]
def lower18 (b:ℕ):ℤ:=((survivors18.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive18 : ∀ b∈data.masks,lower18 b≤data.budget 18→b∈survivors18.map Prod.fst :=
  by decide +kernel

private theorem classify18_0 (b:ℕ) (mem:b∈[0, 8130, 9069, 15535, 17453, 23535, 26432, 30850]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven104.prices[3]) (cert_member ScalarArchive.ScalarEleven104.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven106.prices[4]) (cert_member ScalarArchive.ScalarEleven106.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven106.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven106.prices[5]) (cert_member ScalarArchive.ScalarEleven106.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven106.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven104.prices[4]) (cert_member ScalarArchive.ScalarEleven104.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven104.prices[5]) (cert_member ScalarArchive.ScalarEleven104.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven104.prices[6]) (cert_member ScalarArchive.ScalarEleven104.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven104.prices[7]) (cert_member ScalarArchive.ScalarEleven104.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven105.prices[1]) (cert_member ScalarArchive.ScalarEleven105.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven105.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_8 (b:ℕ) (mem:b∈[35410, 38288, 43327, 46845, 52863, 53693, 60690, 62160]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven105.prices[2]) (cert_member ScalarArchive.ScalarEleven105.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven105.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven105.prices[3]) (cert_member ScalarArchive.ScalarEleven105.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven105.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven105.prices[4]) (cert_member ScalarArchive.ScalarEleven105.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven105.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven105.prices[6]) (cert_member ScalarArchive.ScalarEleven105.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven105.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven105.prices[7]) (cert_member ScalarArchive.ScalarEleven105.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven105.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven106.prices[0]) (cert_member ScalarArchive.ScalarEleven106.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven106.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven106.prices[1]) (cert_member ScalarArchive.ScalarEleven106.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven106.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven106.prices[3]) (cert_member ScalarArchive.ScalarEleven106.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven106.checked) (by decide +kernel) (by decide +kernel)

theorem classify18 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 18 b (lower18 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8130, 9069, 15535, 17453, 23535, 26432, 30850] ∨ b∈[35410, 38288, 43327, 46845, 52863, 53693, 60690, 62160] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify18_0 b e
  · exact classify18_8 b e

end Binary57.LocalPrices.FamilyEleven07
