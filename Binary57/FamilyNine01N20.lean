import Binary57.FamilyNine01Index
import Binary57.ScalarNine019
import Binary57.ScalarNine020
import Binary57.ScalarNine021
import Binary57.ScalarNine022
import Binary57.ScalarNine023
namespace Binary57.LocalPrices.FamilyNine01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors20 : List (ℕ × ℤ) := [(42623,10), (47547,10), (50559,10), (55995,10)]
def lower20 (b:ℕ):ℤ:=((survivors20.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive20 : ∀ b∈data.masks,lower20 b≤data.budget 20→b∈survivors20.map Prod.fst :=
  by decide +kernel

private theorem classify20_0 (b:ℕ) (mem:b∈[0, 816, 1220, 2036, 6192, 6912, 7412, 8132]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify20_8 (b:ℕ) (mem:b∈[10527, 10799, 11739, 12011, 12591, 12831, 13803, 14043]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine019.prices[6]) (cert_member ScalarArchive.ScalarNine019.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine019.prices[7]) (cert_member ScalarArchive.ScalarNine019.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine020.prices[0]) (cert_member ScalarArchive.ScalarNine020.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine020.prices[1]) (cert_member ScalarArchive.ScalarNine020.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine020.prices[2]) (cert_member ScalarArchive.ScalarNine020.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine020.prices[3]) (cert_member ScalarArchive.ScalarNine020.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine020.prices[4]) (cert_member ScalarArchive.ScalarNine020.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine020.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_16 (b:ℕ) (mem:b∈[18735, 18975, 19947, 20187, 20767, 21039, 21979, 22251]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine020.prices[5]) (cert_member ScalarArchive.ScalarNine020.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine020.prices[6]) (cert_member ScalarArchive.ScalarNine020.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine020.prices[7]) (cert_member ScalarArchive.ScalarNine020.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine021.prices[0]) (cert_member ScalarArchive.ScalarNine021.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine021.prices[1]) (cert_member ScalarArchive.ScalarNine021.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine021.prices[2]) (cert_member ScalarArchive.ScalarNine021.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine021.prices[3]) (cert_member ScalarArchive.ScalarNine021.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine021.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_24 (b:ℕ) (mem:b∈[24624, 25344, 25844, 26564, 30720, 31536, 31940, 32756]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify20_32 (b:ℕ) (mem:b∈[34964, 35748, 35920, 36704, 37028, 37780, 37984, 38736]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify20_40 (b:ℕ) (mem:b∈[41355, 41659, 42319, 42623, 47547, 47755, 48511, 48719]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine021.prices[4]) (cert_member ScalarArchive.ScalarNine021.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine021.prices[5]) (cert_member ScalarArchive.ScalarNine021.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine021.prices[6]) (cert_member ScalarArchive.ScalarNine021.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine022.prices[0]) (cert_member ScalarArchive.ScalarNine022.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine022.prices[2]) (cert_member ScalarArchive.ScalarNine022.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine022.prices[3]) (cert_member ScalarArchive.ScalarNine022.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine022.prices[4]) (cert_member ScalarArchive.ScalarNine022.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine022.prices[5]) (cert_member ScalarArchive.ScalarNine022.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine022.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_48 (b:ℕ) (mem:b∈[49595, 49803, 50559, 50767, 55691, 55995, 56655, 56959]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine022.prices[6]) (cert_member ScalarArchive.ScalarNine022.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine022.prices[7]) (cert_member ScalarArchive.ScalarNine022.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine023.prices[1]) (cert_member ScalarArchive.ScalarNine023.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine023.prices[2]) (cert_member ScalarArchive.ScalarNine023.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine023.prices[3]) (cert_member ScalarArchive.ScalarNine023.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine023.prices[5]) (cert_member ScalarArchive.ScalarNine023.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine023.prices[6]) (cert_member ScalarArchive.ScalarNine023.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine023.prices[7]) (cert_member ScalarArchive.ScalarNine023.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine023.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_56 (b:ℕ) (mem:b∈[59556, 60308, 60512, 61264, 61588, 62372, 62544, 63328]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify20 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 20 b (lower20 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 816, 1220, 2036, 6192, 6912, 7412, 8132] ∨ b∈[10527, 10799, 11739, 12011, 12591, 12831, 13803, 14043] ∨ b∈[18735, 18975, 19947, 20187, 20767, 21039, 21979, 22251] ∨ b∈[24624, 25344, 25844, 26564, 30720, 31536, 31940, 32756] ∨ b∈[34964, 35748, 35920, 36704, 37028, 37780, 37984, 38736] ∨ b∈[41355, 41659, 42319, 42623, 47547, 47755, 48511, 48719] ∨ b∈[49595, 49803, 50559, 50767, 55691, 55995, 56655, 56959] ∨ b∈[59556, 60308, 60512, 61264, 61588, 62372, 62544, 63328] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify20_0 b e
  · exact classify20_8 b e
  · exact classify20_16 b e
  · exact classify20_24 b e
  · exact classify20_32 b e
  · exact classify20_40 b e
  · exact classify20_48 b e
  · exact classify20_56 b e

end Binary57.LocalPrices.FamilyNine01
