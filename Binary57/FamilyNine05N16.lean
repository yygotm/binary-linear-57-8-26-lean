import Binary57.FamilyNine05Index
import Binary57.ScalarNine049
namespace Binary57.LocalPrices.FamilyNine05
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(0,24)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 5120, 50176, 53248]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine049.prices[3]) (cert_member ScalarArchive.ScalarNine049.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine049.prices[5]) (cert_member ScalarArchive.ScalarNine049.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine049.prices[4]) (cert_member ScalarArchive.ScalarNine049.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine049.prices[6]) (cert_member ScalarArchive.ScalarNine049.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine049.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 5120, 50176, 53248] := by decide +kernel
  rcases cover b mem with e
  · exact classify16_0 b e

end Binary57.LocalPrices.FamilyNine05
