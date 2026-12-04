import Binary57.FamilyEleven06Index
import Binary57.ScalarEleven091
import Binary57.ScalarEleven092
import Binary57.ScalarEleven093
import Binary57.ScalarEleven094
import Binary57.ScalarEleven095
namespace Binary57.LocalPrices.FamilyEleven06
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,11), (2069,14), (12156,18), (20492,18), (22553,18), (32624,14), (34371,26), (41258,14), (43327,14), (54863,18), (56922,14)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 2069, 10089, 12156, 20492, 22553, 30565, 32624]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven091.prices[7]) (cert_member ScalarArchive.ScalarEleven091.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven091.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven092.prices[6]) (cert_member ScalarArchive.ScalarEleven092.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven092.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven092.prices[0]) (cert_member ScalarArchive.ScalarEleven092.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven092.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven092.prices[2]) (cert_member ScalarArchive.ScalarEleven092.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven092.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven092.prices[4]) (cert_member ScalarArchive.ScalarEleven092.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven092.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven093.prices[0]) (cert_member ScalarArchive.ScalarEleven093.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven093.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven093.prices[1]) (cert_member ScalarArchive.ScalarEleven093.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven093.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven093.prices[3]) (cert_member ScalarArchive.ScalarEleven093.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven093.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[34371, 36438, 41258, 43327, 54863, 56922, 61734, 63795]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven093.prices[5]) (cert_member ScalarArchive.ScalarEleven093.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven093.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven093.prices[6]) (cert_member ScalarArchive.ScalarEleven093.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven093.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven094.prices[0]) (cert_member ScalarArchive.ScalarEleven094.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven094.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven094.prices[2]) (cert_member ScalarArchive.ScalarEleven094.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven094.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven094.prices[4]) (cert_member ScalarArchive.ScalarEleven094.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven094.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven094.prices[6]) (cert_member ScalarArchive.ScalarEleven094.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven094.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven094.prices[7]) (cert_member ScalarArchive.ScalarEleven094.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven094.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven095.prices[0]) (cert_member ScalarArchive.ScalarEleven095.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven095.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2069, 10089, 12156, 20492, 22553, 30565, 32624] ∨ b∈[34371, 36438, 41258, 43327, 54863, 56922, 61734, 63795] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyEleven06
