import Binary57.FamilyNine06Index
import Binary57.ScalarNine050
namespace Binary57.LocalPrices.FamilyNine06
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(8127,30), (64319,30)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 8127, 58496, 64319]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine050.prices[2]) (cert_member ScalarArchive.ScalarNine050.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine050.prices[0]) (cert_member ScalarArchive.ScalarNine050.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine050.checked) (by decide +kernel) (by decide +kernel)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8127, 58496, 64319] := by decide +kernel
  rcases cover b mem with e
  · exact classify12_0 b e

end Binary57.LocalPrices.FamilyNine06
