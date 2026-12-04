import Binary57.FamilyNine04Index
import Binary57.ScalarNine045
import Binary57.ScalarNine046
import Binary57.ScalarNine047
namespace Binary57.LocalPrices.FamilyNine04
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(0,20), (748,18), (6258,18), (52632,18), (55046,18)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 748, 6258, 6814, 11750, 12042, 13716, 14200]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine045.prices[2]) (cert_member ScalarArchive.ScalarNine045.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine047.prices[5]) (cert_member ScalarArchive.ScalarNine047.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine047.prices[0]) (cert_member ScalarArchive.ScalarNine047.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine047.prices[3]) (cert_member ScalarArchive.ScalarNine047.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine045.prices[3]) (cert_member ScalarArchive.ScalarNine045.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine045.prices[4]) (cert_member ScalarArchive.ScalarNine045.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine045.prices[5]) (cert_member ScalarArchive.ScalarNine045.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine045.prices[6]) (cert_member ScalarArchive.ScalarNine045.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine045.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[19505, 20189, 21571, 22191, 25047, 25403, 31141, 31561]) :
    ScalarClaim index 16 b (lower16 b) := by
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

private theorem classify16_16 (b:ℕ) (mem:b∈[33193, 33605, 39387, 39735, 44111, 44707, 46141, 46801]) :
    ScalarClaim index 16 b (lower16 b) := by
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

private theorem classify16_24 (b:ℕ) (mem:b∈[52632, 53108, 54762, 55046, 57470, 58002, 63500, 64224]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine046.prices[0]) (cert_member ScalarArchive.ScalarNine046.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine046.prices[1]) (cert_member ScalarArchive.ScalarNine046.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine046.prices[2]) (cert_member ScalarArchive.ScalarNine046.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine046.prices[4]) (cert_member ScalarArchive.ScalarNine046.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine046.prices[5]) (cert_member ScalarArchive.ScalarNine046.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine046.prices[6]) (cert_member ScalarArchive.ScalarNine046.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine047.prices[1]) (cert_member ScalarArchive.ScalarNine047.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine047.prices[2]) (cert_member ScalarArchive.ScalarNine047.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine047.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 748, 6258, 6814, 11750, 12042, 13716, 14200] ∨ b∈[19505, 20189, 21571, 22191, 25047, 25403, 31141, 31561] ∨ b∈[33193, 33605, 39387, 39735, 44111, 44707, 46141, 46801] ∨ b∈[52632, 53108, 54762, 55046, 57470, 58002, 63500, 64224] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify16_0 b e
  · exact classify16_8 b e
  · exact classify16_16 b e
  · exact classify16_24 b e

end Binary57.LocalPrices.FamilyNine04
