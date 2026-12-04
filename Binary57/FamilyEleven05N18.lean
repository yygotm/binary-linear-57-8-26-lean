import Binary57.FamilyEleven05Index
import Binary57.ScalarEleven087
namespace Binary57.LocalPrices.FamilyEleven05
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors18 : List (ℕ × ℤ) := [(38628,22)]
def lower18 (b:ℕ):ℤ:=((survivors18.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive18 : ∀ b∈data.masks,lower18 b≤data.budget 18→b∈survivors18.map Prod.fst :=
  by decide +kernel

private theorem classify18_0 (b:ℕ) (mem:b∈[0, 8130, 35110, 38628]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven087.prices[2]) (cert_member ScalarArchive.ScalarEleven087.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven087.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven087.prices[6]) (cert_member ScalarArchive.ScalarEleven087.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven087.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven087.prices[3]) (cert_member ScalarArchive.ScalarEleven087.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven087.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven087.prices[5]) (cert_member ScalarArchive.ScalarEleven087.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven087.checked) (by decide +kernel) (by decide +kernel)

theorem classify18 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 18 b (lower18 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8130, 35110, 38628] := by decide +kernel
  rcases cover b mem with e
  · exact classify18_0 b e

end Binary57.LocalPrices.FamilyEleven05
