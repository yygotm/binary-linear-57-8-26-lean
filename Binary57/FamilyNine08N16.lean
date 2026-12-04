import Binary57.FamilyNine08Index
import Binary57.ScalarNine057
namespace Binary57.LocalPrices.FamilyNine08
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(0,16)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 386, 578, 960, 31805, 32191, 32383, 32765]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine057.prices[0]) (cert_member ScalarArchive.ScalarNine057.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine057.prices[1]) (cert_member ScalarArchive.ScalarNine057.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine057.prices[6]) (cert_member ScalarArchive.ScalarNine057.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine057.prices[7]) (cert_member ScalarArchive.ScalarNine057.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify16_8 (b:ℕ) (mem:b∈[46333, 46463, 46783, 46909, 51392, 51522, 51842, 51968]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine057.prices[2]) (cert_member ScalarArchive.ScalarNine057.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine057.prices[3]) (cert_member ScalarArchive.ScalarNine057.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine057.prices[4]) (cert_member ScalarArchive.ScalarNine057.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine057.prices[5]) (cert_member ScalarArchive.ScalarNine057.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine057.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 386, 578, 960, 31805, 32191, 32383, 32765] ∨ b∈[46333, 46463, 46783, 46909, 51392, 51522, 51842, 51968] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify16_0 b e
  · exact classify16_8 b e

end Binary57.LocalPrices.FamilyNine08
