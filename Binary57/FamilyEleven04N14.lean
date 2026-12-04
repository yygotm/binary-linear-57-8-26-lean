import Binary57.FamilyEleven04Index
import Binary57.ScalarEleven074
import Binary57.ScalarEleven075
import Binary57.ScalarEleven076
import Binary57.ScalarEleven077
import Binary57.ScalarEleven078
import Binary57.ScalarEleven079
import Binary57.ScalarEleven080
import Binary57.ScalarEleven081
namespace Binary57.LocalPrices.FamilyEleven04
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,14), (683,20), (7229,20), (8313,25), (8914,19), (15428,19), (17544,15), (25841,24), (26202,18), (30924,16), (35088,16), (35771,24), (38189,24), (38790,20), (43970,15), (46420,15), (47103,19), (52632,15), (60897,24), (61258,16), (61916,18)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven074.prices[5]) (cert_member ScalarArchive.ScalarEleven074.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven080.prices[1]) (cert_member ScalarArchive.ScalarEleven080.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven080.prices[3]) (cert_member ScalarArchive.ScalarEleven080.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven080.prices[4]) (cert_member ScalarArchive.ScalarEleven080.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven080.prices[6]) (cert_member ScalarArchive.ScalarEleven080.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven081.prices[0]) (cert_member ScalarArchive.ScalarEleven081.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven074.prices[7]) (cert_member ScalarArchive.ScalarEleven074.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven075.prices[0]) (cert_member ScalarArchive.ScalarEleven075.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven075.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven075.prices[2]) (cert_member ScalarArchive.ScalarEleven075.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven075.prices[3]) (cert_member ScalarArchive.ScalarEleven075.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven075.prices[4]) (cert_member ScalarArchive.ScalarEleven075.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven075.prices[5]) (cert_member ScalarArchive.ScalarEleven075.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven075.prices[7]) (cert_member ScalarArchive.ScalarEleven075.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven076.prices[1]) (cert_member ScalarArchive.ScalarEleven076.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven076.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven076.prices[3]) (cert_member ScalarArchive.ScalarEleven076.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven076.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven076.prices[4]) (cert_member ScalarArchive.ScalarEleven076.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven076.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_16 (b:ℕ) (mem:b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven076.prices[6]) (cert_member ScalarArchive.ScalarEleven076.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven076.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven077.prices[0]) (cert_member ScalarArchive.ScalarEleven077.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven077.prices[2]) (cert_member ScalarArchive.ScalarEleven077.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven077.prices[4]) (cert_member ScalarArchive.ScalarEleven077.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven077.prices[5]) (cert_member ScalarArchive.ScalarEleven077.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven077.prices[7]) (cert_member ScalarArchive.ScalarEleven077.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven078.prices[1]) (cert_member ScalarArchive.ScalarEleven078.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven078.prices[3]) (cert_member ScalarArchive.ScalarEleven078.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven078.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_24 (b:ℕ) (mem:b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven078.prices[5]) (cert_member ScalarArchive.ScalarEleven078.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven078.prices[6]) (cert_member ScalarArchive.ScalarEleven078.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven078.prices[7]) (cert_member ScalarArchive.ScalarEleven078.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven079.prices[0]) (cert_member ScalarArchive.ScalarEleven079.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven079.prices[2]) (cert_member ScalarArchive.ScalarEleven079.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven079.prices[4]) (cert_member ScalarArchive.ScalarEleven079.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven079.prices[6]) (cert_member ScalarArchive.ScalarEleven079.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven079.prices[7]) (cert_member ScalarArchive.ScalarEleven079.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven079.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111] ∨ b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335] ∨ b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103] ∨ b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify14_0 b e
  · exact classify14_8 b e
  · exact classify14_16 b e
  · exact classify14_24 b e

end Binary57.LocalPrices.FamilyEleven04
