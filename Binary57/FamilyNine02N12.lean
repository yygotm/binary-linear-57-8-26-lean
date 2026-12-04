import Binary57.FamilyNine02Index
import Binary57.ScalarNine000
import Binary57.ScalarNine001
namespace Binary57.LocalPrices.FamilyNine02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(9695,26), (11615,26)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 2176, 9695, 11615, 21512, 23688, 29143, 31063]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine001.prices[1]) (cert_member ScalarArchive.ScalarNine001.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine000.prices[1]) (cert_member ScalarArchive.ScalarNine000.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine000.prices[2]) (cert_member ScalarArchive.ScalarNine000.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine000.prices[3]) (cert_member ScalarArchive.ScalarNine000.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine000.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_8 (b:ℕ) (mem:b∈[33552, 35728, 42703, 44623, 55064, 57240, 62151, 64071]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine000.prices[4]) (cert_member ScalarArchive.ScalarNine000.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine000.prices[5]) (cert_member ScalarArchive.ScalarNine000.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine000.prices[6]) (cert_member ScalarArchive.ScalarNine000.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine000.prices[7]) (cert_member ScalarArchive.ScalarNine000.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine000.checked) (by decide +kernel) (by decide +kernel)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2176, 9695, 11615, 21512, 23688, 29143, 31063] ∨ b∈[33552, 35728, 42703, 44623, 55064, 57240, 62151, 64071] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyNine02
