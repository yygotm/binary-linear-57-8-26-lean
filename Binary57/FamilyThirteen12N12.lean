import Binary57.FamilyThirteen12Index
import Binary57.ScalarThirteen078
import Binary57.ScalarThirteen079
namespace Binary57.LocalPrices.FamilyThirteen12
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,16), (6980,20), (25652,24), (32624,20), (43984,20), (53220,20), (54432,26)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 6980, 12125, 13337, 19305, 20525, 25652, 32624]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen078.prices[1]) (cert_member ScalarArchive.ScalarThirteen078.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen079.prices[6]) (cert_member ScalarArchive.ScalarThirteen079.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen078.prices[3]) (cert_member ScalarArchive.ScalarThirteen078.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen078.prices[5]) (cert_member ScalarArchive.ScalarThirteen078.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen078.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_8 (b:ℕ) (mem:b∈[33933, 40905, 43984, 45204, 53220, 54432, 57529, 64509]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen078.prices[7]) (cert_member ScalarArchive.ScalarThirteen078.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen078.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen079.prices[0]) (cert_member ScalarArchive.ScalarThirteen079.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen079.prices[2]) (cert_member ScalarArchive.ScalarThirteen079.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen079.prices[4]) (cert_member ScalarArchive.ScalarThirteen079.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen079.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 6980, 12125, 13337, 19305, 20525, 25652, 32624] ∨ b∈[33933, 40905, 43984, 45204, 53220, 54432, 57529, 64509] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify12_0 b e
  · exact classify12_8 b e

end Binary57.LocalPrices.FamilyThirteen12
