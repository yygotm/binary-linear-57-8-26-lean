import Binary57.FamilyFifteen08Index
import Binary57.ScalarFifteen072
import Binary57.ScalarFifteen073
import Binary57.ScalarFifteen074
import Binary57.ScalarFifteen075
namespace Binary57.LocalPrices.FamilyFifteen08
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,20), (3487,18), (14312,18), (14967,20), (17994,18), (29090,20), (34589,16), (35458,20), (45301,22), (49495,20), (52424,28), (64288,18)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 3487, 14312, 14967, 17994, 19413, 29090, 31805]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen072.prices[3]) (cert_member ScalarArchive.ScalarFifteen072.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen074.prices[1]) (cert_member ScalarArchive.ScalarFifteen074.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen072.prices[5]) (cert_member ScalarArchive.ScalarFifteen072.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen072.prices[7]) (cert_member ScalarArchive.ScalarFifteen072.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen073.prices[1]) (cert_member ScalarArchive.ScalarFifteen073.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen073.prices[2]) (cert_member ScalarArchive.ScalarFifteen073.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen073.prices[4]) (cert_member ScalarArchive.ScalarFifteen073.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen073.prices[5]) (cert_member ScalarArchive.ScalarFifteen073.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen073.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[34589, 35458, 45301, 48490, 49495, 52424, 63167, 64288]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen073.prices[7]) (cert_member ScalarArchive.ScalarFifteen073.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen074.prices[3]) (cert_member ScalarArchive.ScalarFifteen074.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen074.prices[5]) (cert_member ScalarArchive.ScalarFifteen074.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen074.prices[6]) (cert_member ScalarArchive.ScalarFifteen074.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen075.prices[0]) (cert_member ScalarArchive.ScalarFifteen075.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen075.prices[2]) (cert_member ScalarArchive.ScalarFifteen075.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen075.prices[3]) (cert_member ScalarArchive.ScalarFifteen075.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen075.prices[5]) (cert_member ScalarArchive.ScalarFifteen075.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen075.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 3487, 14312, 14967, 17994, 19413, 29090, 31805] ∨ b∈[34589, 35458, 45301, 48490, 49495, 52424, 63167, 64288] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen08
