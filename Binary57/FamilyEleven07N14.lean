import Binary57.FamilyEleven07Index
import Binary57.ScalarEleven101
import Binary57.ScalarEleven102
import Binary57.ScalarEleven103
import Binary57.ScalarEleven104
namespace Binary57.LocalPrices.FamilyEleven07
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,10), (8130,14), (17453,16), (26432,14), (30850,18), (35410,16), (43327,14), (46845,19), (52863,12), (62160,25)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 8130, 9069, 15535, 17453, 23535, 26432, 30850]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven101.prices[2]) (cert_member ScalarArchive.ScalarEleven101.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven101.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven104.prices[1]) (cert_member ScalarArchive.ScalarEleven104.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven104.prices[2]) (cert_member ScalarArchive.ScalarEleven104.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven101.prices[3]) (cert_member ScalarArchive.ScalarEleven101.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven101.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven101.prices[5]) (cert_member ScalarArchive.ScalarEleven101.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven101.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven101.prices[6]) (cert_member ScalarArchive.ScalarEleven101.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven101.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven102.prices[0]) (cert_member ScalarArchive.ScalarEleven102.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven102.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven102.prices[2]) (cert_member ScalarArchive.ScalarEleven102.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven102.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[35410, 38288, 43327, 46845, 52863, 53693, 60690, 62160]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven102.prices[4]) (cert_member ScalarArchive.ScalarEleven102.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven102.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven102.prices[5]) (cert_member ScalarArchive.ScalarEleven102.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven102.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven102.prices[7]) (cert_member ScalarArchive.ScalarEleven102.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven102.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven103.prices[1]) (cert_member ScalarArchive.ScalarEleven103.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven103.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven103.prices[3]) (cert_member ScalarArchive.ScalarEleven103.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven103.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven103.prices[4]) (cert_member ScalarArchive.ScalarEleven103.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven103.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven103.prices[5]) (cert_member ScalarArchive.ScalarEleven103.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven103.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven103.prices[7]) (cert_member ScalarArchive.ScalarEleven103.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven103.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8130, 9069, 15535, 17453, 23535, 26432, 30850] ∨ b∈[35410, 38288, 43327, 46845, 52863, 53693, 60690, 62160] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyEleven07
