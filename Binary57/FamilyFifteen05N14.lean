import Binary57.FamilyFifteen05Index
import Binary57.ScalarFifteen003
import Binary57.ScalarFifteen004
import Binary57.ScalarFifteen005
import Binary57.ScalarFifteen006
namespace Binary57.LocalPrices.FamilyFifteen05
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,24), (2192,24), (9684,26), (11588,26), (21536,20), (23728,16), (29172,14), (35712,20), (55088,16), (57248,20), (62180,14)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 2192, 9684, 11588, 21536, 23728, 29172, 31076]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen003.prices[6]) (cert_member ScalarArchive.ScalarFifteen003.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen004.prices[4]) (cert_member ScalarArchive.ScalarFifteen004.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen006.prices[7]) (cert_member ScalarArchive.ScalarFifteen006.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen004.prices[0]) (cert_member ScalarArchive.ScalarFifteen004.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen004.prices[2]) (cert_member ScalarArchive.ScalarFifteen004.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen004.prices[6]) (cert_member ScalarArchive.ScalarFifteen004.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen005.prices[0]) (cert_member ScalarArchive.ScalarFifteen005.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen005.prices[1]) (cert_member ScalarArchive.ScalarFifteen005.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen005.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[33552, 35712, 42692, 44628, 55088, 57248, 62180, 64116]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen005.prices[2]) (cert_member ScalarArchive.ScalarFifteen005.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen005.prices[4]) (cert_member ScalarArchive.ScalarFifteen005.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen005.prices[5]) (cert_member ScalarArchive.ScalarFifteen005.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen005.prices[6]) (cert_member ScalarArchive.ScalarFifteen005.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen006.prices[0]) (cert_member ScalarArchive.ScalarFifteen006.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen006.prices[2]) (cert_member ScalarArchive.ScalarFifteen006.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen006.prices[4]) (cert_member ScalarArchive.ScalarFifteen006.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen006.prices[5]) (cert_member ScalarArchive.ScalarFifteen006.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen006.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2192, 9684, 11588, 21536, 23728, 29172, 31076] ∨ b∈[33552, 35712, 42692, 44628, 55088, 57248, 62180, 64116] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen05
