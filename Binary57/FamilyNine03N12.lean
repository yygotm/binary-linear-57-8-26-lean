import Binary57.FamilyNine03Index
import Binary57.ScalarNine002
import Binary57.ScalarNine003
import Binary57.ScalarNine004
namespace Binary57.LocalPrices.FamilyNine03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(33587,20), (35767,24), (44643,18), (55099,24), (57279,20), (64107,18)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 2180, 9684, 11600, 21512, 23692, 29148, 31064]) :
    ScalarClaim index 12 b (lower12 b) := by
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

private theorem classify12_8 (b:ℕ) (mem:b∈[33587, 35767, 42727, 44643, 55099, 57279, 62191, 64107]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine002.prices[7]) (cert_member ScalarArchive.ScalarNine002.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine003.prices[1]) (cert_member ScalarArchive.ScalarNine003.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine003.prices[2]) (cert_member ScalarArchive.ScalarNine003.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine003.prices[4]) (cert_member ScalarArchive.ScalarNine003.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine003.prices[6]) (cert_member ScalarArchive.ScalarNine003.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine004.prices[0]) (cert_member ScalarArchive.ScalarNine004.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine004.prices[1]) (cert_member ScalarArchive.ScalarNine004.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine004.prices[3]) (cert_member ScalarArchive.ScalarNine004.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine004.checked) (by decide +kernel) (by decide +kernel)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2180, 9684, 11600, 21512, 23692, 29148, 31064] ∨ b∈[33587, 35767, 42727, 44643, 55099, 57279, 62191, 64107] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyNine03
