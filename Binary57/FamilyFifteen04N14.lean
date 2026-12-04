import Binary57.FamilyFifteen04Index
import Binary57.ScalarFifteen000
import Binary57.ScalarFifteen001
import Binary57.ScalarFifteen002
import Binary57.ScalarFifteen003
namespace Binary57.LocalPrices.FamilyFifteen04
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,24), (2176,24), (9695,22), (11615,22), (23688,20), (29143,14), (31063,14), (35728,20), (42703,14), (44623,14), (55064,20), (62151,14), (64071,14)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 2176, 9695, 11615, 21512, 23688, 29143, 31063]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen000.prices[1]) (cert_member ScalarArchive.ScalarFifteen000.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen000.prices[6]) (cert_member ScalarArchive.ScalarFifteen000.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen003.prices[4]) (cert_member ScalarArchive.ScalarFifteen003.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen000.prices[3]) (cert_member ScalarArchive.ScalarFifteen000.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen000.prices[4]) (cert_member ScalarArchive.ScalarFifteen000.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen001.prices[0]) (cert_member ScalarArchive.ScalarFifteen001.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen001.prices[2]) (cert_member ScalarArchive.ScalarFifteen001.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen001.prices[4]) (cert_member ScalarArchive.ScalarFifteen001.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen001.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[33552, 35728, 42703, 44623, 55064, 57240, 62151, 64071]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen001.prices[5]) (cert_member ScalarArchive.ScalarFifteen001.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen001.prices[7]) (cert_member ScalarArchive.ScalarFifteen001.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen002.prices[1]) (cert_member ScalarArchive.ScalarFifteen002.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen002.prices[3]) (cert_member ScalarArchive.ScalarFifteen002.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen002.prices[5]) (cert_member ScalarArchive.ScalarFifteen002.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen002.prices[6]) (cert_member ScalarArchive.ScalarFifteen002.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen003.prices[0]) (cert_member ScalarArchive.ScalarFifteen003.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen003.prices[2]) (cert_member ScalarArchive.ScalarFifteen003.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen003.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2176, 9695, 11615, 21512, 23688, 29143, 31063] ∨ b∈[33552, 35728, 42703, 44623, 55064, 57240, 62151, 64071] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen04
