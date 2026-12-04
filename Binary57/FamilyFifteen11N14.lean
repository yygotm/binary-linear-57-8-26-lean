import Binary57.FamilyFifteen11Index
import Binary57.ScalarFifteen090
import Binary57.ScalarFifteen091
namespace Binary57.LocalPrices.FamilyFifteen11
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,28), (8130,26), (35110,26), (38628,24)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 8130, 35110, 38628]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen090.prices[3]) (cert_member ScalarArchive.ScalarFifteen090.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen090.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen091.prices[1]) (cert_member ScalarArchive.ScalarFifteen091.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen091.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen090.prices[5]) (cert_member ScalarArchive.ScalarFifteen090.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen090.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen090.prices[7]) (cert_member ScalarArchive.ScalarFifteen090.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen090.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 8130, 35110, 38628] := by decide +kernel
  rcases cover b mem with e
  · exact classify14_0 b e

end Binary57.LocalPrices.FamilyFifteen11
