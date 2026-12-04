import Binary57.FamilyFifteen15Index
import Binary57.ScalarFifteen102
import Binary57.ScalarFifteen103
import Binary57.ScalarFifteen104
import Binary57.ScalarFifteen105
namespace Binary57.LocalPrices.FamilyFifteen15
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,20), (136,20), (275,18), (411,20), (7769,16), (7889,20), (8010,20), (8130,20), (60477,18), (60597,16), (60718,18), (62052,16), (62188,28), (62327,18), (62463,18)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 136, 275, 411, 7769, 7889, 8010, 8130]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen102.prices[1]) (cert_member ScalarArchive.ScalarFifteen102.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen102.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen102.prices[3]) (cert_member ScalarArchive.ScalarFifteen102.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen102.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen102.prices[5]) (cert_member ScalarArchive.ScalarFifteen102.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen102.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen102.prices[7]) (cert_member ScalarArchive.ScalarFifteen102.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen102.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen105.prices[0]) (cert_member ScalarArchive.ScalarFifteen105.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen105.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen105.prices[2]) (cert_member ScalarArchive.ScalarFifteen105.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen105.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen105.prices[4]) (cert_member ScalarArchive.ScalarFifteen105.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen105.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen105.prices[6]) (cert_member ScalarArchive.ScalarFifteen105.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen105.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[60477, 60597, 60718, 60838, 62052, 62188, 62327, 62463]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen103.prices[1]) (cert_member ScalarArchive.ScalarFifteen103.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen103.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen103.prices[3]) (cert_member ScalarArchive.ScalarFifteen103.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen103.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen103.prices[5]) (cert_member ScalarArchive.ScalarFifteen103.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen103.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen103.prices[6]) (cert_member ScalarArchive.ScalarFifteen103.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen103.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen104.prices[0]) (cert_member ScalarArchive.ScalarFifteen104.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen104.prices[2]) (cert_member ScalarArchive.ScalarFifteen104.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen104.prices[4]) (cert_member ScalarArchive.ScalarFifteen104.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen104.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen104.prices[6]) (cert_member ScalarArchive.ScalarFifteen104.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen104.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 136, 275, 411, 7769, 7889, 8010, 8130] ∨ b∈[60477, 60597, 60718, 60838, 62052, 62188, 62327, 62463] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen15
