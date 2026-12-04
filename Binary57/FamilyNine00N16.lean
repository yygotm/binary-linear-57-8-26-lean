import Binary57.FamilyNine00Index
import Binary57.ScalarNine032
import Binary57.ScalarNine033
import Binary57.ScalarNine034
import Binary57.ScalarNine035
import Binary57.ScalarNine036
import Binary57.ScalarNine037
namespace Binary57.LocalPrices.FamilyNine00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(0,12), (408,14), (1158,14), (2310,14), (3096,14), (3456,18), (4614,16), (5760,12), (6912,12), (8070,16), (49176,16), (49536,12), (52224,12), (52632,16), (53790,16)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 408, 1158, 1310, 2206, 2310, 3096, 3456]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine032.prices[1]) (cert_member ScalarArchive.ScalarNine032.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine033.prices[5]) (cert_member ScalarArchive.ScalarNine033.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine032.prices[3]) (cert_member ScalarArchive.ScalarNine032.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine032.prices[4]) (cert_member ScalarArchive.ScalarNine032.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine032.prices[5]) (cert_member ScalarArchive.ScalarNine032.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine032.prices[7]) (cert_member ScalarArchive.ScalarNine032.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine033.prices[1]) (cert_member ScalarArchive.ScalarNine033.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine033.prices[3]) (cert_member ScalarArchive.ScalarNine033.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine033.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[4614, 5022, 5760, 5912, 6808, 6912, 7710, 8070]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine033.prices[7]) (cert_member ScalarArchive.ScalarNine033.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine034.prices[4]) (cert_member ScalarArchive.ScalarNine034.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine036.prices[7]) (cert_member ScalarArchive.ScalarNine036.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine037.prices[0]) (cert_member ScalarArchive.ScalarNine037.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine037.prices[1]) (cert_member ScalarArchive.ScalarNine037.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine037.prices[3]) (cert_member ScalarArchive.ScalarNine037.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine037.prices[4]) (cert_member ScalarArchive.ScalarNine037.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine037.prices[6]) (cert_member ScalarArchive.ScalarNine037.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine037.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_16 (b:ℕ) (mem:b∈[25313, 25465, 26215, 26623, 27263, 27623, 28409, 28513]) :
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

private theorem classify16_24 (b:ℕ) (mem:b∈[28903, 29055, 29793, 30201, 30841, 31201, 31999, 32103]) :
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

private theorem classify16_32 (b:ℕ) (mem:b∈[41721, 41825, 42623, 42983, 43623, 44031, 44769, 44921]) :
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

private theorem classify16_40 (b:ℕ) (mem:b∈[45311, 45415, 46201, 46561, 47201, 47609, 48359, 48511]) :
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

private theorem classify16_48 (b:ℕ) (mem:b∈[49176, 49536, 50334, 50438, 51334, 51486, 52224, 52632]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine034.prices[1]) (cert_member ScalarArchive.ScalarNine034.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine034.prices[3]) (cert_member ScalarArchive.ScalarNine034.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine034.prices[5]) (cert_member ScalarArchive.ScalarNine034.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine034.prices[6]) (cert_member ScalarArchive.ScalarNine034.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine034.prices[7]) (cert_member ScalarArchive.ScalarNine034.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine035.prices[0]) (cert_member ScalarArchive.ScalarNine035.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine035.prices[2]) (cert_member ScalarArchive.ScalarNine035.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine035.prices[4]) (cert_member ScalarArchive.ScalarNine035.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine035.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_56 (b:ℕ) (mem:b∈[53790, 54150, 54936, 55040, 55936, 56088, 56838, 57246]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine035.prices[6]) (cert_member ScalarArchive.ScalarNine035.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine035.prices[7]) (cert_member ScalarArchive.ScalarNine035.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine036.prices[0]) (cert_member ScalarArchive.ScalarNine036.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine036.prices[1]) (cert_member ScalarArchive.ScalarNine036.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine036.prices[2]) (cert_member ScalarArchive.ScalarNine036.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine036.prices[3]) (cert_member ScalarArchive.ScalarNine036.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine036.prices[4]) (cert_member ScalarArchive.ScalarNine036.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine036.prices[5]) (cert_member ScalarArchive.ScalarNine036.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine036.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 408, 1158, 1310, 2206, 2310, 3096, 3456] ∨ b∈[4614, 5022, 5760, 5912, 6808, 6912, 7710, 8070] ∨ b∈[25313, 25465, 26215, 26623, 27263, 27623, 28409, 28513] ∨ b∈[28903, 29055, 29793, 30201, 30841, 31201, 31999, 32103] ∨ b∈[41721, 41825, 42623, 42983, 43623, 44031, 44769, 44921] ∨ b∈[45311, 45415, 46201, 46561, 47201, 47609, 48359, 48511] ∨ b∈[49176, 49536, 50334, 50438, 51334, 51486, 52224, 52632] ∨ b∈[53790, 54150, 54936, 55040, 55936, 56088, 56838, 57246] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify16_0 b e
  · exact classify16_8 b e
  · exact classify16_16 b e
  · exact classify16_24 b e
  · exact classify16_32 b e
  · exact classify16_40 b e
  · exact classify16_48 b e
  · exact classify16_56 b e

end Binary57.LocalPrices.FamilyNine00
