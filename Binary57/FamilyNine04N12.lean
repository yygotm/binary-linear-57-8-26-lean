import Binary57.FamilyNine04Index
import Binary57.ScalarNine041
import Binary57.ScalarNine042
import Binary57.ScalarNine043
import Binary57.ScalarNine044
import Binary57.ScalarNine045
namespace Binary57.LocalPrices.FamilyNine04
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(20189,25), (21571,19), (22191,21), (25047,24), (25403,26), (31141,24), (31561,26), (33605,19), (39387,25), (39735,21), (44111,24), (44707,24), (46141,26), (46801,26)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 748, 6258, 6814, 11750, 12042, 13716, 14200]) :
    ScalarClaim index 12 b (lower12 b) := by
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

private theorem classify12_8 (b:ℕ) (mem:b∈[19505, 20189, 21571, 22191, 25047, 25403, 31141, 31561]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine041.prices[3]) (cert_member ScalarArchive.ScalarNine041.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine041.prices[5]) (cert_member ScalarArchive.ScalarNine041.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine041.prices[7]) (cert_member ScalarArchive.ScalarNine041.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine042.prices[1]) (cert_member ScalarArchive.ScalarNine042.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine042.prices[3]) (cert_member ScalarArchive.ScalarNine042.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine042.prices[5]) (cert_member ScalarArchive.ScalarNine042.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine042.prices[7]) (cert_member ScalarArchive.ScalarNine042.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine043.prices[1]) (cert_member ScalarArchive.ScalarNine043.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine043.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_16 (b:ℕ) (mem:b∈[33193, 33605, 39387, 39735, 44111, 44707, 46141, 46801]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine043.prices[2]) (cert_member ScalarArchive.ScalarNine043.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine043.prices[4]) (cert_member ScalarArchive.ScalarNine043.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine043.prices[6]) (cert_member ScalarArchive.ScalarNine043.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine044.prices[0]) (cert_member ScalarArchive.ScalarNine044.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine044.prices[2]) (cert_member ScalarArchive.ScalarNine044.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine044.prices[4]) (cert_member ScalarArchive.ScalarNine044.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine044.prices[6]) (cert_member ScalarArchive.ScalarNine044.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine045.prices[0]) (cert_member ScalarArchive.ScalarNine045.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine045.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_24 (b:ℕ) (mem:b∈[52632, 53108, 54762, 55046, 57470, 58002, 63500, 64224]) :
    ScalarClaim index 12 b (lower12 b) := by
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

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 748, 6258, 6814, 11750, 12042, 13716, 14200] ∨ b∈[19505, 20189, 21571, 22191, 25047, 25403, 31141, 31561] ∨ b∈[33193, 33605, 39387, 39735, 44111, 44707, 46141, 46801] ∨ b∈[52632, 53108, 54762, 55046, 57470, 58002, 63500, 64224] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify12_0 b e
  · exact classify12_8 b e
  · exact classify12_16 b e
  · exact classify12_24 b e

end Binary57.LocalPrices.FamilyNine04
