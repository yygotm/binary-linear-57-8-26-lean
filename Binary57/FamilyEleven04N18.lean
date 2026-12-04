import Binary57.FamilyEleven04Index
import Binary57.ScalarEleven081
import Binary57.ScalarEleven082
import Binary57.ScalarEleven083
import Binary57.ScalarEleven084
import Binary57.ScalarEleven085
namespace Binary57.LocalPrices.FamilyEleven04
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors18 : List (ℕ × ℤ) := [(0,22), (8313,17), (25841,16), (35771,16), (38189,16), (38790,15), (60897,16)]
def lower18 (b:ℕ):ℤ:=((survivors18.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive18 : ∀ b∈data.masks,lower18 b≤data.budget 18→b∈survivors18.map Prod.fst :=
  by decide +kernel

private theorem classify18_0 (b:ℕ) (mem:b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven081.prices[2]) (cert_member ScalarArchive.ScalarEleven081.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven084.prices[5]) (cert_member ScalarArchive.ScalarEleven084.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven084.prices[6]) (cert_member ScalarArchive.ScalarEleven084.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven084.prices[7]) (cert_member ScalarArchive.ScalarEleven084.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven085.prices[1]) (cert_member ScalarArchive.ScalarEleven085.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven085.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven085.prices[2]) (cert_member ScalarArchive.ScalarEleven085.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven085.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven081.prices[3]) (cert_member ScalarArchive.ScalarEleven081.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)

private theorem classify18_8 (b:ℕ) (mem:b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven081.prices[4]) (cert_member ScalarArchive.ScalarEleven081.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven081.prices[5]) (cert_member ScalarArchive.ScalarEleven081.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven081.prices[7]) (cert_member ScalarArchive.ScalarEleven081.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven082.prices[0]) (cert_member ScalarArchive.ScalarEleven082.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven082.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven082.prices[1]) (cert_member ScalarArchive.ScalarEleven082.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven082.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven082.prices[2]) (cert_member ScalarArchive.ScalarEleven082.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven082.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_16 (b:ℕ) (mem:b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven082.prices[3]) (cert_member ScalarArchive.ScalarEleven082.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven082.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven082.prices[5]) (cert_member ScalarArchive.ScalarEleven082.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven082.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven082.prices[7]) (cert_member ScalarArchive.ScalarEleven082.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven082.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven083.prices[1]) (cert_member ScalarArchive.ScalarEleven083.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven083.prices[2]) (cert_member ScalarArchive.ScalarEleven083.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven083.prices[3]) (cert_member ScalarArchive.ScalarEleven083.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven083.prices[4]) (cert_member ScalarArchive.ScalarEleven083.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven083.prices[5]) (cert_member ScalarArchive.ScalarEleven083.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven083.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_24 (b:ℕ) (mem:b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven083.prices[6]) (cert_member ScalarArchive.ScalarEleven083.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven083.prices[7]) (cert_member ScalarArchive.ScalarEleven083.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven084.prices[1]) (cert_member ScalarArchive.ScalarEleven084.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven084.prices[2]) (cert_member ScalarArchive.ScalarEleven084.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven084.prices[3]) (cert_member ScalarArchive.ScalarEleven084.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven084.prices[4]) (cert_member ScalarArchive.ScalarEleven084.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven084.checked) (by decide +kernel) (by decide +kernel)

theorem classify18 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 18 b (lower18 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111] ∨ b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335] ∨ b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103] ∨ b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify18_0 b e
  · exact classify18_8 b e
  · exact classify18_16 b e
  · exact classify18_24 b e

end Binary57.LocalPrices.FamilyEleven04
