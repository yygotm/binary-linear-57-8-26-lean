import Binary57.FamilyThirteen02Index
import Binary57.ScalarThirteen040
import Binary57.ScalarThirteen041
import Binary57.ScalarThirteen042
import Binary57.ScalarThirteen043
import Binary57.ScalarThirteen044
import Binary57.ScalarThirteen045
import Binary57.ScalarThirteen046
namespace Binary57.LocalPrices.FamilyThirteen02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(479,7), (4133,15), (6967,15), (8271,11), (12725,17), (15015,17), (18031,19), (26623,19), (35447,19), (52679,10), (55087,17), (56381,13), (60503,10), (63167,13), (64941,17)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 479, 2765, 2834, 4133, 4602, 6888, 6967]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen043.prices[6]) (cert_member ScalarArchive.ScalarThirteen043.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen041.prices[6]) (cert_member ScalarArchive.ScalarThirteen041.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen043.prices[1]) (cert_member ScalarArchive.ScalarThirteen043.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen045.prices[6]) (cert_member ScalarArchive.ScalarThirteen045.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen045.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[8271, 8592, 10882, 11101, 12394, 12725, 15015, 15224]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen046.prices[0]) (cert_member ScalarArchive.ScalarThirteen046.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen040.prices[2]) (cert_member ScalarArchive.ScalarThirteen040.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen040.prices[4]) (cert_member ScalarArchive.ScalarThirteen040.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen040.prices[6]) (cert_member ScalarArchive.ScalarThirteen040.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify16_16 (b:ℕ) (mem:b∈[18031, 18352, 19618, 19837, 22090, 22421, 23687, 23896]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen041.prices[0]) (cert_member ScalarArchive.ScalarThirteen041.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen041.prices[1]) (cert_member ScalarArchive.ScalarThirteen041.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen041.prices[2]) (cert_member ScalarArchive.ScalarThirteen041.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen041.prices[3]) (cert_member ScalarArchive.ScalarThirteen041.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify16_24 (b:ℕ) (mem:b∈[26144, 26623, 27885, 27954, 30213, 30682, 31944, 32023]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen041.prices[5]) (cert_member ScalarArchive.ScalarThirteen041.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen041.prices[7]) (cert_member ScalarArchive.ScalarThirteen041.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen042.prices[0]) (cert_member ScalarArchive.ScalarThirteen042.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen042.prices[1]) (cert_member ScalarArchive.ScalarThirteen042.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen042.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_32 (b:ℕ) (mem:b∈[32954, 33125, 35447, 35752, 37023, 37184, 39506, 39821]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen042.prices[2]) (cert_member ScalarArchive.ScalarThirteen042.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen042.prices[4]) (cert_member ScalarArchive.ScalarThirteen042.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen042.prices[5]) (cert_member ScalarArchive.ScalarThirteen042.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen042.prices[6]) (cert_member ScalarArchive.ScalarThirteen042.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen042.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_40 (b:ℕ) (mem:b∈[41205, 41258, 43576, 44007, 45264, 45327, 47645, 48066]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen042.prices[7]) (cert_member ScalarArchive.ScalarThirteen042.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen043.prices[2]) (cert_member ScalarArchive.ScalarThirteen043.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen043.prices[3]) (cert_member ScalarArchive.ScalarThirteen043.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen043.prices[4]) (cert_member ScalarArchive.ScalarThirteen043.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify16_48 (b:ℕ) (mem:b∈[50901, 50954, 52248, 52679, 55024, 55087, 56381, 56802]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen043.prices[7]) (cert_member ScalarArchive.ScalarThirteen043.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen044.prices[1]) (cert_member ScalarArchive.ScalarThirteen044.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen044.prices[3]) (cert_member ScalarArchive.ScalarThirteen044.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen044.prices[5]) (cert_member ScalarArchive.ScalarThirteen044.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify16_56 (b:ℕ) (mem:b∈[59034, 59205, 60503, 60808, 63167, 63328, 64626, 64941]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen044.prices[6]) (cert_member ScalarArchive.ScalarThirteen044.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen045.prices[0]) (cert_member ScalarArchive.ScalarThirteen045.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen045.prices[2]) (cert_member ScalarArchive.ScalarThirteen045.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen045.prices[4]) (cert_member ScalarArchive.ScalarThirteen045.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen045.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 479, 2765, 2834, 4133, 4602, 6888, 6967] ∨ b∈[8271, 8592, 10882, 11101, 12394, 12725, 15015, 15224] ∨ b∈[18031, 18352, 19618, 19837, 22090, 22421, 23687, 23896] ∨ b∈[26144, 26623, 27885, 27954, 30213, 30682, 31944, 32023] ∨ b∈[32954, 33125, 35447, 35752, 37023, 37184, 39506, 39821] ∨ b∈[41205, 41258, 43576, 44007, 45264, 45327, 47645, 48066] ∨ b∈[50901, 50954, 52248, 52679, 55024, 55087, 56381, 56802] ∨ b∈[59034, 59205, 60503, 60808, 63167, 63328, 64626, 64941] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify16_0 b e
  · exact classify16_8 b e
  · exact classify16_16 b e
  · exact classify16_24 b e
  · exact classify16_32 b e
  · exact classify16_40 b e
  · exact classify16_48 b e
  · exact classify16_56 b e

end Binary57.LocalPrices.FamilyThirteen02
