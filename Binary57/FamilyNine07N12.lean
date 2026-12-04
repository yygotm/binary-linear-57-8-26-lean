import Binary57.FamilyNine07Index
import Binary57.ScalarNine051
import Binary57.ScalarNine052
namespace Binary57.LocalPrices.FamilyNine07
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(21039,22), (27067,25), (30267,25), (36139,20), (37547,25), (43327,24), (46783,22)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 8064, 9236, 15252, 19887, 21039, 27067, 30267]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine051.prices[1]) (cert_member ScalarArchive.ScalarNine051.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine051.prices[3]) (cert_member ScalarArchive.ScalarNine051.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine051.prices[5]) (cert_member ScalarArchive.ScalarNine051.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine051.prices[7]) (cert_member ScalarArchive.ScalarNine051.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine051.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_8 (b:ℕ) (mem:b∈[36139, 37547, 43327, 46783, 49284, 57092, 58512, 64272]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine052.prices[1]) (cert_member ScalarArchive.ScalarNine052.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine052.prices[3]) (cert_member ScalarArchive.ScalarNine052.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine052.prices[5]) (cert_member ScalarArchive.ScalarNine052.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine052.prices[7]) (cert_member ScalarArchive.ScalarNine052.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8064, 9236, 15252, 19887, 21039, 27067, 30267] ∨ b∈[36139, 37547, 43327, 46783, 49284, 57092, 58512, 64272] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyNine07
