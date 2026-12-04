import Binary57.FamilyEleven01Index
import Binary57.ScalarEleven000
import Binary57.ScalarEleven001
import Binary57.ScalarEleven002
import Binary57.ScalarEleven003
namespace Binary57.LocalPrices.FamilyEleven01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors10 : List (ℕ × ℤ) := [(2197,24), (9695,22), (23733,24), (29183,18), (31082,22), (35750,24), (42732,18), (44665,22), (55059,20), (62156,22), (64089,22)]
def lower10 (b:ℕ):ℤ:=((survivors10.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive10 : ∀ b∈data.masks,lower10 b≤data.budget 10→b∈survivors10.map Prod.fst :=
  by decide +kernel

private theorem classify10_0 (b:ℕ) (mem:b∈[0, 2197, 9695, 11594, 21536, 23733, 29183, 31082]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven000.prices[0]) (cert_member ScalarArchive.ScalarEleven000.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven000.prices[4]) (cert_member ScalarArchive.ScalarEleven000.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven003.prices[2]) (cert_member ScalarArchive.ScalarEleven003.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven000.prices[1]) (cert_member ScalarArchive.ScalarEleven000.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven000.prices[2]) (cert_member ScalarArchive.ScalarEleven000.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven000.prices[6]) (cert_member ScalarArchive.ScalarEleven000.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven000.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven001.prices[0]) (cert_member ScalarArchive.ScalarEleven001.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven001.prices[2]) (cert_member ScalarArchive.ScalarEleven001.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven001.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_8 (b:ℕ) (mem:b∈[33587, 35750, 42732, 44665, 55059, 57222, 62156, 64089]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven001.prices[3]) (cert_member ScalarArchive.ScalarEleven001.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven001.prices[5]) (cert_member ScalarArchive.ScalarEleven001.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven001.prices[7]) (cert_member ScalarArchive.ScalarEleven001.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven001.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven002.prices[1]) (cert_member ScalarArchive.ScalarEleven002.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven002.prices[3]) (cert_member ScalarArchive.ScalarEleven002.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven002.prices[4]) (cert_member ScalarArchive.ScalarEleven002.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven002.prices[6]) (cert_member ScalarArchive.ScalarEleven002.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven002.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven003.prices[0]) (cert_member ScalarArchive.ScalarEleven003.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven003.checked) (by decide +kernel) (by decide +kernel)

theorem classify10 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 10 b (lower10 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2197, 9695, 11594, 21536, 23733, 29183, 31082] ∨ b∈[33587, 35750, 42732, 44665, 55059, 57222, 62156, 64089] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify10_0 b e
  · exact classify10_8 b e

end Binary57.LocalPrices.FamilyEleven01
