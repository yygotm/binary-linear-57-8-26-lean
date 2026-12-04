import Binary57.FamilyEleven06Index
import Binary57.ScalarEleven095
import Binary57.ScalarEleven096
import Binary57.ScalarEleven097
namespace Binary57.LocalPrices.FamilyEleven06
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors18 : List (ℕ × ℤ) := [(34371,18)]
def lower18 (b:ℕ):ℤ:=((survivors18.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive18 : ∀ b∈data.masks,lower18 b≤data.budget 18→b∈survivors18.map Prod.fst :=
  by decide +kernel

private theorem classify18_0 (b:ℕ) (mem:b∈[0, 2069, 10089, 12156, 20492, 22553, 30565, 32624]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven095.prices[1]) (cert_member ScalarArchive.ScalarEleven095.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven095.prices[5]) (cert_member ScalarArchive.ScalarEleven095.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven095.prices[2]) (cert_member ScalarArchive.ScalarEleven095.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven095.prices[3]) (cert_member ScalarArchive.ScalarEleven095.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven095.prices[4]) (cert_member ScalarArchive.ScalarEleven095.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven095.prices[6]) (cert_member ScalarArchive.ScalarEleven095.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven095.prices[7]) (cert_member ScalarArchive.ScalarEleven095.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven096.prices[0]) (cert_member ScalarArchive.ScalarEleven096.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven096.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_8 (b:ℕ) (mem:b∈[34371, 36438, 41258, 43327, 54863, 56922, 61734, 63795]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven096.prices[2]) (cert_member ScalarArchive.ScalarEleven096.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven096.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven096.prices[3]) (cert_member ScalarArchive.ScalarEleven096.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven096.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven096.prices[4]) (cert_member ScalarArchive.ScalarEleven096.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven096.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven096.prices[5]) (cert_member ScalarArchive.ScalarEleven096.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven096.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven096.prices[6]) (cert_member ScalarArchive.ScalarEleven096.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven096.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven096.prices[7]) (cert_member ScalarArchive.ScalarEleven096.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven096.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven097.prices[0]) (cert_member ScalarArchive.ScalarEleven097.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven097.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven097.prices[1]) (cert_member ScalarArchive.ScalarEleven097.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven097.checked) (by decide +kernel) (by decide +kernel)

theorem classify18 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 18 b (lower18 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2069, 10089, 12156, 20492, 22553, 30565, 32624] ∨ b∈[34371, 36438, 41258, 43327, 54863, 56922, 61734, 63795] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify18_0 b e
  · exact classify18_8 b e

end Binary57.LocalPrices.FamilyEleven06
