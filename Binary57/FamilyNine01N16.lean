import Binary57.FamilyNine01Index
import Binary57.ScalarNine014
import Binary57.ScalarNine015
import Binary57.ScalarNine016
import Binary57.ScalarNine017
import Binary57.ScalarNine018
import Binary57.ScalarNine019
namespace Binary57.LocalPrices.FamilyNine01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(0,12), (816,12), (1220,16), (6912,14), (8132,14), (24624,12), (25344,16), (30720,14), (31536,12), (31940,14)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 816, 1220, 2036, 6192, 6912, 7412, 8132]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine014.prices[5]) (cert_member ScalarArchive.ScalarNine014.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine019.prices[5]) (cert_member ScalarArchive.ScalarNine019.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine014.prices[7]) (cert_member ScalarArchive.ScalarNine014.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine015.prices[0]) (cert_member ScalarArchive.ScalarNine015.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine018.prices[3]) (cert_member ScalarArchive.ScalarNine018.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine019.prices[0]) (cert_member ScalarArchive.ScalarNine019.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine019.prices[1]) (cert_member ScalarArchive.ScalarNine019.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine019.prices[3]) (cert_member ScalarArchive.ScalarNine019.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine019.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[10527, 10799, 11739, 12011, 12591, 12831, 13803, 14043]) :
    ScalarClaim index 16 b (lower16 b) := by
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

private theorem classify16_16 (b:ℕ) (mem:b∈[18735, 18975, 19947, 20187, 20767, 21039, 21979, 22251]) :
    ScalarClaim index 16 b (lower16 b) := by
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

private theorem classify16_24 (b:ℕ) (mem:b∈[24624, 25344, 25844, 26564, 30720, 31536, 31940, 32756]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine015.prices[2]) (cert_member ScalarArchive.ScalarNine015.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine015.prices[4]) (cert_member ScalarArchive.ScalarNine015.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine015.prices[5]) (cert_member ScalarArchive.ScalarNine015.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine015.prices[6]) (cert_member ScalarArchive.ScalarNine015.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine016.prices[0]) (cert_member ScalarArchive.ScalarNine016.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine016.prices[2]) (cert_member ScalarArchive.ScalarNine016.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine016.prices[4]) (cert_member ScalarArchive.ScalarNine016.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine016.prices[5]) (cert_member ScalarArchive.ScalarNine016.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine016.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_32 (b:ℕ) (mem:b∈[34964, 35748, 35920, 36704, 37028, 37780, 37984, 38736]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine016.prices[6]) (cert_member ScalarArchive.ScalarNine016.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine016.prices[7]) (cert_member ScalarArchive.ScalarNine016.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine017.prices[0]) (cert_member ScalarArchive.ScalarNine017.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine017.prices[1]) (cert_member ScalarArchive.ScalarNine017.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine017.prices[2]) (cert_member ScalarArchive.ScalarNine017.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine017.prices[3]) (cert_member ScalarArchive.ScalarNine017.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine017.prices[4]) (cert_member ScalarArchive.ScalarNine017.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine017.prices[5]) (cert_member ScalarArchive.ScalarNine017.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine017.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_40 (b:ℕ) (mem:b∈[41355, 41659, 42319, 42623, 47547, 47755, 48511, 48719]) :
    ScalarClaim index 16 b (lower16 b) := by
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

private theorem classify16_48 (b:ℕ) (mem:b∈[49595, 49803, 50559, 50767, 55691, 55995, 56655, 56959]) :
    ScalarClaim index 16 b (lower16 b) := by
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

private theorem classify16_56 (b:ℕ) (mem:b∈[59556, 60308, 60512, 61264, 61588, 62372, 62544, 63328]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine017.prices[6]) (cert_member ScalarArchive.ScalarNine017.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine017.prices[7]) (cert_member ScalarArchive.ScalarNine017.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine018.prices[0]) (cert_member ScalarArchive.ScalarNine018.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine018.prices[1]) (cert_member ScalarArchive.ScalarNine018.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine018.prices[2]) (cert_member ScalarArchive.ScalarNine018.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine018.prices[4]) (cert_member ScalarArchive.ScalarNine018.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine018.prices[5]) (cert_member ScalarArchive.ScalarNine018.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine018.prices[6]) (cert_member ScalarArchive.ScalarNine018.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine018.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 816, 1220, 2036, 6192, 6912, 7412, 8132] ∨ b∈[10527, 10799, 11739, 12011, 12591, 12831, 13803, 14043] ∨ b∈[18735, 18975, 19947, 20187, 20767, 21039, 21979, 22251] ∨ b∈[24624, 25344, 25844, 26564, 30720, 31536, 31940, 32756] ∨ b∈[34964, 35748, 35920, 36704, 37028, 37780, 37984, 38736] ∨ b∈[41355, 41659, 42319, 42623, 47547, 47755, 48511, 48719] ∨ b∈[49595, 49803, 50559, 50767, 55691, 55995, 56655, 56959] ∨ b∈[59556, 60308, 60512, 61264, 61588, 62372, 62544, 63328] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify16_0 b e
  · exact classify16_8 b e
  · exact classify16_16 b e
  · exact classify16_24 b e
  · exact classify16_32 b e
  · exact classify16_40 b e
  · exact classify16_48 b e
  · exact classify16_56 b e

end Binary57.LocalPrices.FamilyNine01
