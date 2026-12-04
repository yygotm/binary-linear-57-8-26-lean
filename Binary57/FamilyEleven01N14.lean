import Binary57.FamilyEleven01Index
import Binary57.ScalarEleven003
import Binary57.ScalarEleven004
import Binary57.ScalarEleven005
import Binary57.ScalarEleven006
namespace Binary57.LocalPrices.FamilyEleven01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,14), (2197,22), (9695,12), (11594,20), (21536,14), (33587,14), (55059,18), (57222,18)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 2197, 9695, 11594, 21536, 23733, 29183, 31082]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven003.prices[4]) (cert_member ScalarArchive.ScalarEleven003.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven004.prices[2]) (cert_member ScalarArchive.ScalarEleven004.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven006.prices[2]) (cert_member ScalarArchive.ScalarEleven006.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven006.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven003.prices[6]) (cert_member ScalarArchive.ScalarEleven003.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven003.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven004.prices[0]) (cert_member ScalarArchive.ScalarEleven004.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven004.prices[3]) (cert_member ScalarArchive.ScalarEleven004.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven004.prices[4]) (cert_member ScalarArchive.ScalarEleven004.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven004.prices[5]) (cert_member ScalarArchive.ScalarEleven004.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven004.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[33587, 35750, 42732, 44665, 55059, 57222, 62156, 64089]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven004.prices[7]) (cert_member ScalarArchive.ScalarEleven004.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven004.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven005.prices[0]) (cert_member ScalarArchive.ScalarEleven005.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven005.prices[1]) (cert_member ScalarArchive.ScalarEleven005.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven005.prices[2]) (cert_member ScalarArchive.ScalarEleven005.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven005.prices[4]) (cert_member ScalarArchive.ScalarEleven005.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven005.prices[6]) (cert_member ScalarArchive.ScalarEleven005.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven005.prices[7]) (cert_member ScalarArchive.ScalarEleven005.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven005.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven006.prices[0]) (cert_member ScalarArchive.ScalarEleven006.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven006.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2197, 9695, 11594, 21536, 23733, 29183, 31082] ∨ b∈[33587, 35750, 42732, 44665, 55059, 57222, 62156, 64089] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyEleven01
