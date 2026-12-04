import Binary57.FamilyNine02Index
import Binary57.ScalarNine002
namespace Binary57.LocalPrices.FamilyNine02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors20 : List (ℕ × ℤ) := []
def lower20 (b:ℕ):ℤ:=((survivors20.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive20 : ∀ b∈data.masks,lower20 b≤data.budget 20→b∈survivors20.map Prod.fst :=
  by decide +kernel

private theorem classify20_0 (b:ℕ) (mem:b∈[0, 2176, 9695, 11615, 21512, 23688, 29143, 31063]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine002.prices[5]) (cert_member ScalarArchive.ScalarNine002.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine002.prices[4]) (cert_member ScalarArchive.ScalarNine002.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)

private theorem classify20_8 (b:ℕ) (mem:b∈[33552, 35728, 42703, 44623, 55064, 57240, 62151, 64071]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)

theorem classify20 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 20 b (lower20 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2176, 9695, 11615, 21512, 23688, 29143, 31063] ∨ b∈[33552, 35728, 42703, 44623, 55064, 57240, 62151, 64071] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify20_0 b e
  · exact classify20_8 b e

end Binary57.LocalPrices.FamilyNine02
