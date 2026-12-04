import Binary57.FamilyThirteen02Index
import Binary57.ScalarThirteen032
import Binary57.ScalarThirteen033
import Binary57.ScalarThirteen034
import Binary57.ScalarThirteen035
import Binary57.ScalarThirteen036
import Binary57.ScalarThirteen037
import Binary57.ScalarThirteen038
import Binary57.ScalarThirteen039
import Binary57.ScalarThirteen040
namespace Binary57.LocalPrices.FamilyThirteen02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,12), (2834,16), (4602,14), (6888,14), (8592,16), (10882,16), (12394,19), (15224,19), (18352,15), (19618,19), (22090,12), (23896,18), (26144,15), (27954,19), (30682,18), (31944,12), (32954,16), (35752,16), (37184,12), (39506,12), (41258,14), (43576,20), (45264,18), (48066,18), (50954,16), (52248,14), (55024,20), (56802,12), (59034,16), (60808,14), (63328,12), (64626,20)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 479, 2765, 2834, 4133, 4602, 6888, 6967]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen032.prices[3]) (cert_member ScalarArchive.ScalarThirteen032.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen034.prices[7]) (cert_member ScalarArchive.ScalarThirteen034.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen037.prices[3]) (cert_member ScalarArchive.ScalarThirteen037.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen039.prices[7]) (cert_member ScalarArchive.ScalarThirteen039.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[8271, 8592, 10882, 11101, 12394, 12725, 15015, 15224]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen040.prices[1]) (cert_member ScalarArchive.ScalarThirteen040.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen032.prices[5]) (cert_member ScalarArchive.ScalarThirteen032.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen032.prices[7]) (cert_member ScalarArchive.ScalarThirteen032.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen033.prices[1]) (cert_member ScalarArchive.ScalarThirteen033.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen033.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_16 (b:ℕ) (mem:b∈[18031, 18352, 19618, 19837, 22090, 22421, 23687, 23896]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen033.prices[3]) (cert_member ScalarArchive.ScalarThirteen033.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen033.prices[5]) (cert_member ScalarArchive.ScalarThirteen033.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen033.prices[7]) (cert_member ScalarArchive.ScalarThirteen033.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen034.prices[1]) (cert_member ScalarArchive.ScalarThirteen034.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen034.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_24 (b:ℕ) (mem:b∈[26144, 26623, 27885, 27954, 30213, 30682, 31944, 32023]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen034.prices[3]) (cert_member ScalarArchive.ScalarThirteen034.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen034.prices[5]) (cert_member ScalarArchive.ScalarThirteen034.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen035.prices[1]) (cert_member ScalarArchive.ScalarThirteen035.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen035.prices[3]) (cert_member ScalarArchive.ScalarThirteen035.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_32 (b:ℕ) (mem:b∈[32954, 33125, 35447, 35752, 37023, 37184, 39506, 39821]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen035.prices[5]) (cert_member ScalarArchive.ScalarThirteen035.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen035.prices[7]) (cert_member ScalarArchive.ScalarThirteen035.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen036.prices[1]) (cert_member ScalarArchive.ScalarThirteen036.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen036.prices[3]) (cert_member ScalarArchive.ScalarThirteen036.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_40 (b:ℕ) (mem:b∈[41205, 41258, 43576, 44007, 45264, 45327, 47645, 48066]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen036.prices[5]) (cert_member ScalarArchive.ScalarThirteen036.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen036.prices[7]) (cert_member ScalarArchive.ScalarThirteen036.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen037.prices[1]) (cert_member ScalarArchive.ScalarThirteen037.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen037.prices[5]) (cert_member ScalarArchive.ScalarThirteen037.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen037.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_48 (b:ℕ) (mem:b∈[50901, 50954, 52248, 52679, 55024, 55087, 56381, 56802]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen037.prices[7]) (cert_member ScalarArchive.ScalarThirteen037.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen038.prices[1]) (cert_member ScalarArchive.ScalarThirteen038.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen038.prices[3]) (cert_member ScalarArchive.ScalarThirteen038.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen038.prices[5]) (cert_member ScalarArchive.ScalarThirteen038.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen038.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_56 (b:ℕ) (mem:b∈[59034, 59205, 60503, 60808, 63167, 63328, 64626, 64941]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen038.prices[7]) (cert_member ScalarArchive.ScalarThirteen038.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen039.prices[1]) (cert_member ScalarArchive.ScalarThirteen039.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen039.prices[3]) (cert_member ScalarArchive.ScalarThirteen039.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen039.prices[5]) (cert_member ScalarArchive.ScalarThirteen039.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 479, 2765, 2834, 4133, 4602, 6888, 6967] ∨ b∈[8271, 8592, 10882, 11101, 12394, 12725, 15015, 15224] ∨ b∈[18031, 18352, 19618, 19837, 22090, 22421, 23687, 23896] ∨ b∈[26144, 26623, 27885, 27954, 30213, 30682, 31944, 32023] ∨ b∈[32954, 33125, 35447, 35752, 37023, 37184, 39506, 39821] ∨ b∈[41205, 41258, 43576, 44007, 45264, 45327, 47645, 48066] ∨ b∈[50901, 50954, 52248, 52679, 55024, 55087, 56381, 56802] ∨ b∈[59034, 59205, 60503, 60808, 63167, 63328, 64626, 64941] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify12_0 b e
  · exact classify12_8 b e
  · exact classify12_16 b e
  · exact classify12_24 b e
  · exact classify12_32 b e
  · exact classify12_40 b e
  · exact classify12_48 b e
  · exact classify12_56 b e

end Binary57.LocalPrices.FamilyThirteen02
