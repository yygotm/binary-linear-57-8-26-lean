import Binary57.FamilyNine08Index
import Binary57.ScalarNine055
import Binary57.ScalarNine056
namespace Binary57.LocalPrices.FamilyNine08
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(31805,24), (32191,25), (32383,25), (46333,26), (46463,23), (46783,23)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 386, 578, 960, 31805, 32191, 32383, 32765]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine055.prices[2]) (cert_member ScalarArchive.ScalarNine055.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine055.prices[4]) (cert_member ScalarArchive.ScalarNine055.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine055.prices[6]) (cert_member ScalarArchive.ScalarNine055.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine055.prices[7]) (cert_member ScalarArchive.ScalarNine055.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine055.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_8 (b:ℕ) (mem:b∈[46333, 46463, 46783, 46909, 51392, 51522, 51842, 51968]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine056.prices[1]) (cert_member ScalarArchive.ScalarNine056.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine056.prices[3]) (cert_member ScalarArchive.ScalarNine056.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine056.prices[5]) (cert_member ScalarArchive.ScalarNine056.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine056.prices[6]) (cert_member ScalarArchive.ScalarNine056.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 386, 578, 960, 31805, 32191, 32383, 32765] ∨ b∈[46333, 46463, 46783, 46909, 51392, 51522, 51842, 51968] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyNine08
