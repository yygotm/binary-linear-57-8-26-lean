import Binary57.FamilyThirteen12Index
import Binary57.ScalarThirteen080
import Binary57.ScalarThirteen081
namespace Binary57.LocalPrices.FamilyThirteen12
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(12125,16), (33933,21), (57529,16), (64509,16)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 6980, 12125, 13337, 19305, 20525, 25652, 32624]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen080.prices[0]) (cert_member ScalarArchive.ScalarThirteen080.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen080.prices[1]) (cert_member ScalarArchive.ScalarThirteen080.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen080.prices[2]) (cert_member ScalarArchive.ScalarThirteen080.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen080.prices[3]) (cert_member ScalarArchive.ScalarThirteen080.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify16_8 (b:ℕ) (mem:b∈[33933, 40905, 43984, 45204, 53220, 54432, 57529, 64509]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen080.prices[5]) (cert_member ScalarArchive.ScalarThirteen080.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen080.prices[6]) (cert_member ScalarArchive.ScalarThirteen080.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen080.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen081.prices[0]) (cert_member ScalarArchive.ScalarThirteen081.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen081.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen081.prices[2]) (cert_member ScalarArchive.ScalarThirteen081.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen081.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 6980, 12125, 13337, 19305, 20525, 25652, 32624] ∨ b∈[33933, 40905, 43984, 45204, 53220, 54432, 57529, 64509] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify16_0 b e
  · exact classify16_8 b e

end Binary57.LocalPrices.FamilyThirteen12
