import Binary57.FamilyEleven06Index
import Binary57.ScalarEleven087
import Binary57.ScalarEleven088
import Binary57.ScalarEleven089
import Binary57.ScalarEleven090
import Binary57.ScalarEleven091
namespace Binary57.LocalPrices.FamilyEleven06
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors10 : List (ℕ × ℤ) := [(2069,20), (10089,26), (12156,16), (20492,24), (22553,16), (30565,20), (32624,20), (34371,28), (36438,26), (41258,24), (43327,24), (54863,22), (56922,24), (61734,20), (63795,26)]
def lower10 (b:ℕ):ℤ:=((survivors10.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive10 : ∀ b∈data.masks,lower10 b≤data.budget 10→b∈survivors10.map Prod.fst :=
  by decide +kernel

private theorem classify10_0 (b:ℕ) (mem:b∈[0, 2069, 10089, 12156, 20492, 22553, 30565, 32624]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven087.prices[7]) (cert_member ScalarArchive.ScalarEleven087.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven087.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven088.prices[7]) (cert_member ScalarArchive.ScalarEleven088.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven088.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven088.prices[1]) (cert_member ScalarArchive.ScalarEleven088.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven088.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven088.prices[3]) (cert_member ScalarArchive.ScalarEleven088.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven088.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven088.prices[5]) (cert_member ScalarArchive.ScalarEleven088.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven088.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven089.prices[1]) (cert_member ScalarArchive.ScalarEleven089.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven089.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven089.prices[3]) (cert_member ScalarArchive.ScalarEleven089.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven089.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven089.prices[5]) (cert_member ScalarArchive.ScalarEleven089.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven089.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_8 (b:ℕ) (mem:b∈[34371, 36438, 41258, 43327, 54863, 56922, 61734, 63795]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven089.prices[7]) (cert_member ScalarArchive.ScalarEleven089.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven089.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven090.prices[1]) (cert_member ScalarArchive.ScalarEleven090.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven090.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven090.prices[3]) (cert_member ScalarArchive.ScalarEleven090.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven090.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven090.prices[5]) (cert_member ScalarArchive.ScalarEleven090.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven090.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven090.prices[7]) (cert_member ScalarArchive.ScalarEleven090.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven090.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven091.prices[1]) (cert_member ScalarArchive.ScalarEleven091.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven091.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven091.prices[3]) (cert_member ScalarArchive.ScalarEleven091.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven091.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven091.prices[5]) (cert_member ScalarArchive.ScalarEleven091.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven091.checked) (by decide +kernel) (by decide +kernel)

theorem classify10 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 10 b (lower10 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 2069, 10089, 12156, 20492, 22553, 30565, 32624] ∨ b∈[34371, 36438, 41258, 43327, 54863, 56922, 61734, 63795] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify10_0 b e
  · exact classify10_8 b e

end Binary57.LocalPrices.FamilyEleven06
