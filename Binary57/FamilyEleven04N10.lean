import Binary57.FamilyEleven04Index
import Binary57.ScalarEleven067
import Binary57.ScalarEleven068
import Binary57.ScalarEleven069
import Binary57.ScalarEleven070
import Binary57.ScalarEleven071
import Binary57.ScalarEleven072
import Binary57.ScalarEleven073
import Binary57.ScalarEleven074
namespace Binary57.LocalPrices.FamilyEleven04
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors10 : List (ℕ × ℤ) := [(7830,24), (8313,27), (8914,21), (15428,21), (16111,19), (17955,23), (22709,25), (23070,23), (25841,26), (26202,20), (31335,24), (35771,26), (38189,26), (38790,22), (43369,25), (53043,25), (53669,23), (54030,23), (60897,26), (61916,20), (62327,24)]
def lower10 (b:ℕ):ℤ:=((survivors10.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive10 : ∀ b∈data.masks,lower10 b≤data.budget 10→b∈survivors10.map Prod.fst :=
  by decide +kernel

private theorem classify10_0 (b:ℕ) (mem:b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven067.prices[7]) (cert_member ScalarArchive.ScalarEleven067.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven073.prices[4]) (cert_member ScalarArchive.ScalarEleven073.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven073.prices[5]) (cert_member ScalarArchive.ScalarEleven073.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven073.prices[7]) (cert_member ScalarArchive.ScalarEleven073.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven074.prices[1]) (cert_member ScalarArchive.ScalarEleven074.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven074.prices[3]) (cert_member ScalarArchive.ScalarEleven074.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven074.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven068.prices[1]) (cert_member ScalarArchive.ScalarEleven068.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven068.prices[3]) (cert_member ScalarArchive.ScalarEleven068.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven068.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_8 (b:ℕ) (mem:b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven068.prices[4]) (cert_member ScalarArchive.ScalarEleven068.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven068.prices[6]) (cert_member ScalarArchive.ScalarEleven068.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven069.prices[0]) (cert_member ScalarArchive.ScalarEleven069.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven069.prices[2]) (cert_member ScalarArchive.ScalarEleven069.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven069.prices[4]) (cert_member ScalarArchive.ScalarEleven069.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven069.prices[6]) (cert_member ScalarArchive.ScalarEleven069.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven069.prices[7]) (cert_member ScalarArchive.ScalarEleven069.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven070.prices[1]) (cert_member ScalarArchive.ScalarEleven070.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven070.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_16 (b:ℕ) (mem:b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven070.prices[2]) (cert_member ScalarArchive.ScalarEleven070.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven070.prices[4]) (cert_member ScalarArchive.ScalarEleven070.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven070.prices[6]) (cert_member ScalarArchive.ScalarEleven070.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven071.prices[0]) (cert_member ScalarArchive.ScalarEleven071.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven071.prices[2]) (cert_member ScalarArchive.ScalarEleven071.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven071.prices[3]) (cert_member ScalarArchive.ScalarEleven071.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven071.prices[4]) (cert_member ScalarArchive.ScalarEleven071.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven071.prices[5]) (cert_member ScalarArchive.ScalarEleven071.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven071.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_24 (b:ℕ) (mem:b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven071.prices[6]) (cert_member ScalarArchive.ScalarEleven071.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven071.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven072.prices[0]) (cert_member ScalarArchive.ScalarEleven072.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven072.prices[2]) (cert_member ScalarArchive.ScalarEleven072.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven072.prices[4]) (cert_member ScalarArchive.ScalarEleven072.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven072.prices[6]) (cert_member ScalarArchive.ScalarEleven072.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven072.prices[7]) (cert_member ScalarArchive.ScalarEleven072.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven072.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven073.prices[1]) (cert_member ScalarArchive.ScalarEleven073.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven073.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven073.prices[3]) (cert_member ScalarArchive.ScalarEleven073.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven073.checked) (by decide +kernel) (by decide +kernel)

theorem classify10 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 10 b (lower10 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 683, 7229, 7830, 8313, 8914, 15428, 16111] ∨ b∈[17544, 17955, 22709, 23070, 25841, 26202, 30924, 31335] ∨ b∈[35088, 35771, 38189, 38790, 43369, 43970, 46420, 47103] ∨ b∈[52632, 53043, 53669, 54030, 60897, 61258, 61916, 62327] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify10_0 b e
  · exact classify10_8 b e
  · exact classify10_16 b e
  · exact classify10_24 b e

end Binary57.LocalPrices.FamilyEleven04
