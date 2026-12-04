import Binary57.FamilyEleven07Index
import Binary57.ScalarEleven097
import Binary57.ScalarEleven098
import Binary57.ScalarEleven099
import Binary57.ScalarEleven100
import Binary57.ScalarEleven101
namespace Binary57.LocalPrices.FamilyEleven07
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors10 : List (ℕ × ℤ) := [(0,20), (8130,24), (9069,22), (15535,26), (23535,24), (26432,20), (30850,21), (35410,22), (38288,26), (43327,24), (46845,21), (52863,22), (53693,22), (60690,26), (62160,28)]
def lower10 (b:ℕ):ℤ:=((survivors10.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive10 : ∀ b∈data.masks,lower10 b≤data.budget 10→b∈survivors10.map Prod.fst :=
  by decide +kernel

private theorem classify10_0 (b:ℕ) (mem:b∈[0, 8130, 9069, 15535, 17453, 23535, 26432, 30850]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven097.prices[3]) (cert_member ScalarArchive.ScalarEleven097.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven097.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven100.prices[6]) (cert_member ScalarArchive.ScalarEleven100.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven100.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven101.prices[0]) (cert_member ScalarArchive.ScalarEleven101.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven101.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven097.prices[5]) (cert_member ScalarArchive.ScalarEleven097.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven097.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven097.prices[6]) (cert_member ScalarArchive.ScalarEleven097.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven097.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven098.prices[0]) (cert_member ScalarArchive.ScalarEleven098.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven098.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven098.prices[2]) (cert_member ScalarArchive.ScalarEleven098.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven098.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven098.prices[4]) (cert_member ScalarArchive.ScalarEleven098.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven098.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_8 (b:ℕ) (mem:b∈[35410, 38288, 43327, 46845, 52863, 53693, 60690, 62160]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven098.prices[6]) (cert_member ScalarArchive.ScalarEleven098.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven098.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven099.prices[0]) (cert_member ScalarArchive.ScalarEleven099.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven099.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven099.prices[2]) (cert_member ScalarArchive.ScalarEleven099.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven099.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven099.prices[4]) (cert_member ScalarArchive.ScalarEleven099.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven099.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven099.prices[6]) (cert_member ScalarArchive.ScalarEleven099.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven099.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven100.prices[0]) (cert_member ScalarArchive.ScalarEleven100.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven100.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven100.prices[2]) (cert_member ScalarArchive.ScalarEleven100.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven100.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven100.prices[4]) (cert_member ScalarArchive.ScalarEleven100.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven100.checked) (by decide +kernel) (by decide +kernel)

theorem classify10 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 10 b (lower10 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8130, 9069, 15535, 17453, 23535, 26432, 30850] ∨ b∈[35410, 38288, 43327, 46845, 52863, 53693, 60690, 62160] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify10_0 b e
  · exact classify10_8 b e

end Binary57.LocalPrices.FamilyEleven07
