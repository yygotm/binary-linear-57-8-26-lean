import Binary57.FamilyNine07Index
import Binary57.ScalarNine054
import Binary57.ScalarNine055
namespace Binary57.LocalPrices.FamilyNine07
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors20 : List (ℕ × ℤ) := []
def lower20 (b:ℕ):ℤ:=((survivors20.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive20 : ∀ b∈data.masks,lower20 b≤data.budget 20→b∈survivors20.map Prod.fst :=
  by decide +kernel

private theorem classify20_0 (b:ℕ) (mem:b∈[0, 8064, 9236, 15252, 19887, 21039, 27067, 30267]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine054.prices[1]) (cert_member ScalarArchive.ScalarNine054.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine054.prices[2]) (cert_member ScalarArchive.ScalarNine054.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine054.prices[3]) (cert_member ScalarArchive.ScalarNine054.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine054.prices[4]) (cert_member ScalarArchive.ScalarNine054.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine054.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_8 (b:ℕ) (mem:b∈[36139, 37547, 43327, 46783, 49284, 57092, 58512, 64272]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine054.prices[5]) (cert_member ScalarArchive.ScalarNine054.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine054.prices[6]) (cert_member ScalarArchive.ScalarNine054.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine054.prices[7]) (cert_member ScalarArchive.ScalarNine054.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine055.prices[0]) (cert_member ScalarArchive.ScalarNine055.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify20 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 20 b (lower20 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8064, 9236, 15252, 19887, 21039, 27067, 30267] ∨ b∈[36139, 37547, 43327, 46783, 49284, 57092, 58512, 64272] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify20_0 b e
  · exact classify20_8 b e

end Binary57.LocalPrices.FamilyNine07
