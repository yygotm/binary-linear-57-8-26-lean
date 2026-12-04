import Binary57.FamilyFifteen13Index
import Binary57.ScalarFifteen095
import Binary57.ScalarFifteen096
import Binary57.ScalarFifteen097
import Binary57.ScalarFifteen098
namespace Binary57.LocalPrices.FamilyFifteen13
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,20), (275,18), (15065,16), (15306,20), (16667,18), (31441,14), (31682,18), (37604,28), (37879,18), (43069,20), (43310,18), (53996,16), (54271,18), (59686,20)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 275, 15065, 15306, 16392, 16667, 31441, 31682]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen095.prices[0]) (cert_member ScalarArchive.ScalarFifteen095.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen096.prices[1]) (cert_member ScalarArchive.ScalarFifteen096.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen096.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen095.prices[2]) (cert_member ScalarArchive.ScalarFifteen095.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen095.prices[4]) (cert_member ScalarArchive.ScalarFifteen095.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen095.prices[5]) (cert_member ScalarArchive.ScalarFifteen095.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen095.prices[7]) (cert_member ScalarArchive.ScalarFifteen095.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen095.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen096.prices[3]) (cert_member ScalarArchive.ScalarFifteen096.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen096.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen096.prices[5]) (cert_member ScalarArchive.ScalarFifteen096.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen096.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[37604, 37879, 43069, 43310, 53996, 54271, 59445, 59686]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen096.prices[7]) (cert_member ScalarArchive.ScalarFifteen096.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen096.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen097.prices[1]) (cert_member ScalarArchive.ScalarFifteen097.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen097.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen097.prices[3]) (cert_member ScalarArchive.ScalarFifteen097.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen097.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen097.prices[5]) (cert_member ScalarArchive.ScalarFifteen097.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen097.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen097.prices[7]) (cert_member ScalarArchive.ScalarFifteen097.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen097.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen098.prices[1]) (cert_member ScalarArchive.ScalarFifteen098.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen098.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen098.prices[2]) (cert_member ScalarArchive.ScalarFifteen098.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen098.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen098.prices[4]) (cert_member ScalarArchive.ScalarFifteen098.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen098.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 275, 15065, 15306, 16392, 16667, 31441, 31682] ∨ b∈[37604, 37879, 43069, 43310, 53996, 54271, 59445, 59686] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen13
