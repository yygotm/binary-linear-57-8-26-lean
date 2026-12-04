import Binary57.FamilyFifteen10Index
import Binary57.ScalarFifteen083
import Binary57.ScalarFifteen084
import Binary57.ScalarFifteen085
import Binary57.ScalarFifteen086
import Binary57.ScalarFifteen087
import Binary57.ScalarFifteen088
import Binary57.ScalarFifteen089
import Binary57.ScalarFifteen090
namespace Binary57.LocalPrices.FamilyFifteen10
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,24), (7172,22), (8290,27), (9828,20), (14944,20), (15462,17), (17056,26), (22690,17), (24228,16), (25282,21), (25796,22), (30912,22), (32454,15), (34596,16), (39712,26), (40230,17), (41280,22), (42822,15), (47938,21), (48452,22), (50050,21), (50564,16), (55680,22), (57222,21), (58336,18), (65508,18)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 1542, 6658, 7172, 8290, 9828, 14944, 15462]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen083.prices[1]) (cert_member ScalarArchive.ScalarFifteen083.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen083.prices[4]) (cert_member ScalarArchive.ScalarFifteen083.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen089.prices[3]) (cert_member ScalarArchive.ScalarFifteen089.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen089.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen089.prices[5]) (cert_member ScalarArchive.ScalarFifteen089.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen089.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen089.prices[7]) (cert_member ScalarArchive.ScalarFifteen089.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen089.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen090.prices[1]) (cert_member ScalarArchive.ScalarFifteen090.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen090.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen083.prices[3]) (cert_member ScalarArchive.ScalarFifteen083.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen083.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen083.prices[6]) (cert_member ScalarArchive.ScalarFifteen083.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen083.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[17056, 17574, 22690, 24228, 25282, 25796, 30912, 32454]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen084.prices[0]) (cert_member ScalarArchive.ScalarFifteen084.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen084.prices[1]) (cert_member ScalarArchive.ScalarFifteen084.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen084.prices[3]) (cert_member ScalarArchive.ScalarFifteen084.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen084.prices[5]) (cert_member ScalarArchive.ScalarFifteen084.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen084.prices[7]) (cert_member ScalarArchive.ScalarFifteen084.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen084.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen085.prices[1]) (cert_member ScalarArchive.ScalarFifteen085.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen085.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen085.prices[3]) (cert_member ScalarArchive.ScalarFifteen085.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen085.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen085.prices[5]) (cert_member ScalarArchive.ScalarFifteen085.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen085.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_16 (b:ℕ) (mem:b∈[33058, 34596, 39712, 40230, 41280, 42822, 47938, 48452]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen085.prices[6]) (cert_member ScalarArchive.ScalarFifteen085.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen085.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen086.prices[0]) (cert_member ScalarArchive.ScalarFifteen086.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen086.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen086.prices[2]) (cert_member ScalarArchive.ScalarFifteen086.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen086.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen086.prices[4]) (cert_member ScalarArchive.ScalarFifteen086.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen086.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen086.prices[6]) (cert_member ScalarArchive.ScalarFifteen086.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen086.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen087.prices[0]) (cert_member ScalarArchive.ScalarFifteen087.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen087.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen087.prices[2]) (cert_member ScalarArchive.ScalarFifteen087.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen087.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen087.prices[4]) (cert_member ScalarArchive.ScalarFifteen087.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen087.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_24 (b:ℕ) (mem:b∈[50050, 50564, 55680, 57222, 58336, 58854, 63970, 65508]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen087.prices[6]) (cert_member ScalarArchive.ScalarFifteen087.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen087.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen088.prices[0]) (cert_member ScalarArchive.ScalarFifteen088.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen088.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen088.prices[2]) (cert_member ScalarArchive.ScalarFifteen088.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen088.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen088.prices[4]) (cert_member ScalarArchive.ScalarFifteen088.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen088.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen088.prices[6]) (cert_member ScalarArchive.ScalarFifteen088.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen088.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen088.prices[7]) (cert_member ScalarArchive.ScalarFifteen088.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen088.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen089.prices[0]) (cert_member ScalarArchive.ScalarFifteen089.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen089.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen089.prices[2]) (cert_member ScalarArchive.ScalarFifteen089.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen089.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 1542, 6658, 7172, 8290, 9828, 14944, 15462] ∨ b∈[17056, 17574, 22690, 24228, 25282, 25796, 30912, 32454] ∨ b∈[33058, 34596, 39712, 40230, 41280, 42822, 47938, 48452] ∨ b∈[50050, 50564, 55680, 57222, 58336, 58854, 63970, 65508] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify14_0 b e
  · exact classify14_8 b e
  · exact classify14_16 b e
  · exact classify14_24 b e

end Binary57.LocalPrices.FamilyFifteen10
