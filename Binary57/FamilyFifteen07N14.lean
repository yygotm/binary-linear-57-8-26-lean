import Binary57.FamilyFifteen07Index
import Binary57.ScalarFifteen068
import Binary57.ScalarFifteen069
import Binary57.ScalarFifteen070
import Binary57.ScalarFifteen071
import Binary57.ScalarFifteen072
namespace Binary57.LocalPrices.FamilyFifteen07
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,20), (411,18), (952,20), (9236,18), (9615,14), (9783,20), (10156,16), (50316,28), (50455,22), (50863,20), (50996,16), (57496,22), (58144,20)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 411, 547, 952, 9236, 9615, 9783, 10156]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen068.prices[6]) (cert_member ScalarArchive.ScalarFifteen068.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen069.prices[2]) (cert_member ScalarArchive.ScalarFifteen069.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen070.prices[3]) (cert_member ScalarArchive.ScalarFifteen070.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen071.prices[5]) (cert_member ScalarArchive.ScalarFifteen071.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen071.prices[3]) (cert_member ScalarArchive.ScalarFifteen071.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen071.prices[7]) (cert_member ScalarArchive.ScalarFifteen071.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen072.prices[1]) (cert_member ScalarArchive.ScalarFifteen072.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen069.prices[0]) (cert_member ScalarArchive.ScalarFifteen069.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen069.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[50316, 50455, 50863, 50996, 57496, 57603, 58043, 58144]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen069.prices[4]) (cert_member ScalarArchive.ScalarFifteen069.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen069.prices[6]) (cert_member ScalarArchive.ScalarFifteen069.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen070.prices[0]) (cert_member ScalarArchive.ScalarFifteen070.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen070.prices[2]) (cert_member ScalarArchive.ScalarFifteen070.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen070.prices[5]) (cert_member ScalarArchive.ScalarFifteen070.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen070.prices[6]) (cert_member ScalarArchive.ScalarFifteen070.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen070.prices[7]) (cert_member ScalarArchive.ScalarFifteen070.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen071.prices[1]) (cert_member ScalarArchive.ScalarFifteen071.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen071.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 411, 547, 952, 9236, 9615, 9783, 10156] ∨ b∈[50316, 50455, 50863, 50996, 57496, 57603, 58043, 58144] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen07
