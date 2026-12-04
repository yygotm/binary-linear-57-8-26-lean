import Binary57.FamilyEleven05Index
import Binary57.ScalarEleven086
import Binary57.ScalarEleven087
namespace Binary57.LocalPrices.FamilyEleven05
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,18), (8130,20), (35110,20), (38628,30)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 8130, 35110, 38628]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven086.prices[3]) (cert_member ScalarArchive.ScalarEleven086.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven086.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven087.prices[1]) (cert_member ScalarArchive.ScalarEleven087.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven087.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven086.prices[5]) (cert_member ScalarArchive.ScalarEleven086.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven086.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven086.prices[7]) (cert_member ScalarArchive.ScalarEleven086.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven086.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8130, 35110, 38628] := by decide +kernel
  rcases cover b mem with e
  · exact classify14_0 b e

end Binary57.LocalPrices.FamilyEleven05
