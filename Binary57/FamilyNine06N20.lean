import Binary57.FamilyNine06Index
import Binary57.ScalarNine050
import Binary57.ScalarNine051
namespace Binary57.LocalPrices.FamilyNine06
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors20 : List (ℕ × ℤ) := []
def lower20 (b:ℕ):ℤ:=((survivors20.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive20 : ∀ b∈data.masks,lower20 b≤data.budget 20→b∈survivors20.map Prod.fst :=
  by decide +kernel

private theorem classify20_0 (b:ℕ) (mem:b∈[0, 8127, 58496, 64319]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine051.prices[0]) (cert_member ScalarArchive.ScalarNine051.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine050.prices[7]) (cert_member ScalarArchive.ScalarNine050.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine050.checked) (by decide +kernel) (by decide +kernel)

theorem classify20 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 20 b (lower20 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8127, 58496, 64319] := by decide +kernel
  rcases cover b mem with e
  · exact classify20_0 b e

end Binary57.LocalPrices.FamilyNine06
