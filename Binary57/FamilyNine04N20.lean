import Binary57.FamilyNine04Index
import Binary57.ScalarNine047
import Binary57.ScalarNine048
import Binary57.ScalarNine049
namespace Binary57.LocalPrices.FamilyNine04
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors20 : List (ℕ × ℤ) := []
def lower20 (b:ℕ):ℤ:=((survivors20.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive20 : ∀ b∈data.masks,lower20 b≤data.budget 20→b∈survivors20.map Prod.fst :=
  by decide +kernel

private theorem classify20_0 (b:ℕ) (mem:b∈[0, 748, 6258, 6814, 11750, 12042, 13716, 14200]) :
    ScalarClaim index 20 b (lower20 b) := by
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

private theorem classify20_8 (b:ℕ) (mem:b∈[19505, 20189, 21571, 22191, 25047, 25403, 31141, 31561]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine047.prices[6]) (cert_member ScalarArchive.ScalarNine047.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine047.prices[7]) (cert_member ScalarArchive.ScalarNine047.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine048.prices[0]) (cert_member ScalarArchive.ScalarNine048.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine048.prices[1]) (cert_member ScalarArchive.ScalarNine048.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine048.prices[2]) (cert_member ScalarArchive.ScalarNine048.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine048.prices[3]) (cert_member ScalarArchive.ScalarNine048.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine048.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_16 (b:ℕ) (mem:b∈[33193, 33605, 39387, 39735, 44111, 44707, 46141, 46801]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine048.prices[4]) (cert_member ScalarArchive.ScalarNine048.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine048.prices[5]) (cert_member ScalarArchive.ScalarNine048.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine048.prices[6]) (cert_member ScalarArchive.ScalarNine048.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine048.prices[7]) (cert_member ScalarArchive.ScalarNine048.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine049.prices[0]) (cert_member ScalarArchive.ScalarNine049.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine049.prices[1]) (cert_member ScalarArchive.ScalarNine049.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine049.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_24 (b:ℕ) (mem:b∈[52632, 53108, 54762, 55046, 57470, 58002, 63500, 64224]) :
    ScalarClaim index 20 b (lower20 b) := by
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

theorem classify20 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 20 b (lower20 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 748, 6258, 6814, 11750, 12042, 13716, 14200] ∨ b∈[19505, 20189, 21571, 22191, 25047, 25403, 31141, 31561] ∨ b∈[33193, 33605, 39387, 39735, 44111, 44707, 46141, 46801] ∨ b∈[52632, 53108, 54762, 55046, 57470, 58002, 63500, 64224] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify20_0 b e
  · exact classify20_8 b e
  · exact classify20_16 b e
  · exact classify20_24 b e

end Binary57.LocalPrices.FamilyNine04
