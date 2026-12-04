import Binary57.FamilyEleven05Index
import Binary57.ScalarEleven085
import Binary57.ScalarEleven086
namespace Binary57.LocalPrices.FamilyEleven05
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors10 : List (ℕ × ℤ) := [(8130,30), (35110,30), (38628,32)]
def lower10 (b:ℕ):ℤ:=((survivors10.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive10 : ∀ b∈data.masks,lower10 b≤data.budget 10→b∈survivors10.map Prod.fst :=
  by decide +kernel

private theorem classify10_0 (b:ℕ) (mem:b∈[0, 8130, 35110, 38628]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven085.prices[3]) (cert_member ScalarArchive.ScalarEleven085.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven085.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven086.prices[1]) (cert_member ScalarArchive.ScalarEleven086.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven086.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven085.prices[5]) (cert_member ScalarArchive.ScalarEleven085.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven085.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven085.prices[7]) (cert_member ScalarArchive.ScalarEleven085.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven085.checked) (by decide +kernel) (by decide +kernel)

theorem classify10 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 10 b (lower10 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8130, 35110, 38628] := by decide +kernel
  rcases cover b mem with e
  · exact classify10_0 b e

end Binary57.LocalPrices.FamilyEleven05
