import Binary57.FamilyNine03Index
import Binary57.ScalarNine004
import Binary57.ScalarNine005
namespace Binary57.LocalPrices.FamilyNine03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(0,20), (2180,24), (9684,18), (11600,18)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 2180, 9684, 11600, 21512, 23692, 29148, 31064]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine004.prices[5]) (cert_member ScalarArchive.ScalarNine004.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine005.prices[2]) (cert_member ScalarArchive.ScalarNine005.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine005.prices[7]) (cert_member ScalarArchive.ScalarNine005.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine004.prices[7]) (cert_member ScalarArchive.ScalarNine004.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine005.prices[0]) (cert_member ScalarArchive.ScalarNine005.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine005.prices[3]) (cert_member ScalarArchive.ScalarNine005.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine005.prices[4]) (cert_member ScalarArchive.ScalarNine005.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine005.prices[5]) (cert_member ScalarArchive.ScalarNine005.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine005.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[33587, 35767, 42727, 44643, 55099, 57279, 62191, 64107]) :
    ScalarClaim index 16 b (lower16 b) := by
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

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2180, 9684, 11600, 21512, 23692, 29148, 31064] ∨ b∈[33587, 35767, 42727, 44643, 55099, 57279, 62191, 64107] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify16_0 b e
  · exact classify16_8 b e

end Binary57.LocalPrices.FamilyNine03
