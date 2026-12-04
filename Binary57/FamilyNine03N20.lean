import Binary57.FamilyNine03Index
import Binary57.ScalarNine006
namespace Binary57.LocalPrices.FamilyNine03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors20 : List (ℕ × ℤ) := []
def lower20 (b:ℕ):ℤ:=((survivors20.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive20 : ∀ b∈data.masks,lower20 b≤data.budget 20→b∈survivors20.map Prod.fst :=
  by decide +kernel

private theorem classify20_0 (b:ℕ) (mem:b∈[0, 2180, 9684, 11600, 21512, 23692, 29148, 31064]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify20_8 (b:ℕ) (mem:b∈[33587, 35767, 42727, 44643, 55099, 57279, 62191, 64107]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine006.prices[0]) (cert_member ScalarArchive.ScalarNine006.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine006.prices[1]) (cert_member ScalarArchive.ScalarNine006.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine006.prices[2]) (cert_member ScalarArchive.ScalarNine006.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine006.prices[3]) (cert_member ScalarArchive.ScalarNine006.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)

theorem classify20 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 20 b (lower20 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2180, 9684, 11600, 21512, 23692, 29148, 31064] ∨ b∈[33587, 35767, 42727, 44643, 55099, 57279, 62191, 64107] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify20_0 b e
  · exact classify20_8 b e

end Binary57.LocalPrices.FamilyNine03
