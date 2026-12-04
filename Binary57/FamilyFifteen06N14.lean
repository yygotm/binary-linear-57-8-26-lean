import Binary57.FamilyFifteen06Index
import Binary57.ScalarFifteen007
import Binary57.ScalarFifteen008
import Binary57.ScalarFifteen009
import Binary57.ScalarFifteen010
namespace Binary57.LocalPrices.FamilyFifteen06
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,24), (2194,24), (9666,26), (11600,26), (23702,20), (35714,20), (42706,14), (44608,14), (55060,20)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 2194, 9666, 11600, 21508, 23702, 29126, 31060]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen007.prices[1]) (cert_member ScalarArchive.ScalarFifteen007.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen007.prices[6]) (cert_member ScalarArchive.ScalarFifteen007.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen010.prices[0]) (cert_member ScalarArchive.ScalarFifteen010.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen007.prices[3]) (cert_member ScalarArchive.ScalarFifteen007.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen007.prices[4]) (cert_member ScalarArchive.ScalarFifteen007.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen008.prices[0]) (cert_member ScalarArchive.ScalarFifteen008.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen008.prices[1]) (cert_member ScalarArchive.ScalarFifteen008.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen008.prices[2]) (cert_member ScalarArchive.ScalarFifteen008.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen008.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[33552, 35714, 42706, 44608, 55060, 57222, 62166, 64068]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen008.prices[3]) (cert_member ScalarArchive.ScalarFifteen008.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen008.prices[5]) (cert_member ScalarArchive.ScalarFifteen008.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen008.prices[7]) (cert_member ScalarArchive.ScalarFifteen008.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen009.prices[1]) (cert_member ScalarArchive.ScalarFifteen009.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen009.prices[3]) (cert_member ScalarArchive.ScalarFifteen009.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen009.prices[4]) (cert_member ScalarArchive.ScalarFifteen009.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen009.prices[5]) (cert_member ScalarArchive.ScalarFifteen009.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen009.prices[6]) (cert_member ScalarArchive.ScalarFifteen009.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen009.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2194, 9666, 11600, 21508, 23702, 29126, 31060] ∨ b∈[33552, 35714, 42706, 44608, 55060, 57222, 62166, 64068] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen06
