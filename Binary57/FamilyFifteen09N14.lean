import Binary57.FamilyFifteen09Index
import Binary57.ScalarFifteen075
import Binary57.ScalarFifteen076
import Binary57.ScalarFifteen077
import Binary57.ScalarFifteen078
import Binary57.ScalarFifteen079
import Binary57.ScalarFifteen080
import Binary57.ScalarFifteen081
import Binary57.ScalarFifteen082
namespace Binary57.LocalPrices.FamilyFifteen09
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,24), (748,26), (6258,26), (6814,16), (11750,27), (12042,21), (13716,21), (19505,15), (20189,21), (25047,20), (25403,26), (31141,20), (31561,22), (33193,15), (39387,21), (44111,20), (44707,20), (46141,26), (46801,22), (52632,22), (53108,18), (54762,18), (55046,22), (57470,17), (58002,21), (63500,21)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 748, 6258, 6814, 11750, 12042, 13716, 14200]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen075.prices[7]) (cert_member ScalarArchive.ScalarFifteen075.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen075.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen082.prices[7]) (cert_member ScalarArchive.ScalarFifteen082.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen082.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen082.prices[0]) (cert_member ScalarArchive.ScalarFifteen082.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen082.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen082.prices[5]) (cert_member ScalarArchive.ScalarFifteen082.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen082.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen076.prices[1]) (cert_member ScalarArchive.ScalarFifteen076.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen076.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen076.prices[3]) (cert_member ScalarArchive.ScalarFifteen076.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen076.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen076.prices[5]) (cert_member ScalarArchive.ScalarFifteen076.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen076.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen076.prices[6]) (cert_member ScalarArchive.ScalarFifteen076.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen076.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[19505, 20189, 21571, 22191, 25047, 25403, 31141, 31561]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen077.prices[0]) (cert_member ScalarArchive.ScalarFifteen077.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen077.prices[2]) (cert_member ScalarArchive.ScalarFifteen077.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen077.prices[3]) (cert_member ScalarArchive.ScalarFifteen077.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen077.prices[4]) (cert_member ScalarArchive.ScalarFifteen077.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen077.prices[6]) (cert_member ScalarArchive.ScalarFifteen077.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen077.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen078.prices[0]) (cert_member ScalarArchive.ScalarFifteen078.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen078.prices[2]) (cert_member ScalarArchive.ScalarFifteen078.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen078.prices[4]) (cert_member ScalarArchive.ScalarFifteen078.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen078.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_16 (b:ℕ) (mem:b∈[33193, 33605, 39387, 39735, 44111, 44707, 46141, 46801]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen078.prices[6]) (cert_member ScalarArchive.ScalarFifteen078.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen078.prices[7]) (cert_member ScalarArchive.ScalarFifteen078.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen079.prices[1]) (cert_member ScalarArchive.ScalarFifteen079.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen079.prices[2]) (cert_member ScalarArchive.ScalarFifteen079.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen079.prices[4]) (cert_member ScalarArchive.ScalarFifteen079.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen079.prices[6]) (cert_member ScalarArchive.ScalarFifteen079.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen080.prices[0]) (cert_member ScalarArchive.ScalarFifteen080.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen080.prices[2]) (cert_member ScalarArchive.ScalarFifteen080.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen080.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_24 (b:ℕ) (mem:b∈[52632, 53108, 54762, 55046, 57470, 58002, 63500, 64224]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen080.prices[4]) (cert_member ScalarArchive.ScalarFifteen080.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen080.prices[6]) (cert_member ScalarArchive.ScalarFifteen080.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen081.prices[0]) (cert_member ScalarArchive.ScalarFifteen081.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen081.prices[2]) (cert_member ScalarArchive.ScalarFifteen081.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen081.prices[4]) (cert_member ScalarArchive.ScalarFifteen081.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen081.prices[6]) (cert_member ScalarArchive.ScalarFifteen081.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen082.prices[2]) (cert_member ScalarArchive.ScalarFifteen082.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen082.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen082.prices[3]) (cert_member ScalarArchive.ScalarFifteen082.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen082.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 748, 6258, 6814, 11750, 12042, 13716, 14200] ∨ b∈[19505, 20189, 21571, 22191, 25047, 25403, 31141, 31561] ∨ b∈[33193, 33605, 39387, 39735, 44111, 44707, 46141, 46801] ∨ b∈[52632, 53108, 54762, 55046, 57470, 58002, 63500, 64224] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify14_0 b e
  · exact classify14_8 b e
  · exact classify14_16 b e
  · exact classify14_24 b e

end Binary57.LocalPrices.FamilyFifteen09
