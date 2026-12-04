import Binary57.FamilyNine00Index
import Binary57.ScalarNine024
import Binary57.ScalarNine025
import Binary57.ScalarNine026
import Binary57.ScalarNine027
import Binary57.ScalarNine028
import Binary57.ScalarNine029
import Binary57.ScalarNine030
import Binary57.ScalarNine031
namespace Binary57.LocalPrices.FamilyNine00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(25313,20), (25465,15), (26215,15), (26623,14), (27263,16), (27623,19), (28409,19), (28513,16), (28903,15), (29055,16), (29793,20), (30201,19), (30841,15), (31201,16), (31999,14), (32103,19), (41721,15), (41825,20), (42623,16), (42983,19), (43623,15), (44031,14), (44769,16), (44921,19), (45311,16), (45415,15), (46201,15), (46561,16), (47201,20), (47609,19), (48359,19), (48511,14)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 408, 1158, 1310, 2206, 2310, 3096, 3456]) :
    ScalarClaim index 12 b (lower12 b) := by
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

private theorem classify12_8 (b:ℕ) (mem:b∈[4614, 5022, 5760, 5912, 6808, 6912, 7710, 8070]) :
    ScalarClaim index 12 b (lower12 b) := by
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

private theorem classify12_16 (b:ℕ) (mem:b∈[25313, 25465, 26215, 26623, 27263, 27623, 28409, 28513]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine024.prices[1]) (cert_member ScalarArchive.ScalarNine024.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine024.prices[3]) (cert_member ScalarArchive.ScalarNine024.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine024.prices[5]) (cert_member ScalarArchive.ScalarNine024.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine024.prices[7]) (cert_member ScalarArchive.ScalarNine024.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine025.prices[1]) (cert_member ScalarArchive.ScalarNine025.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine025.prices[3]) (cert_member ScalarArchive.ScalarNine025.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine025.prices[5]) (cert_member ScalarArchive.ScalarNine025.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine025.prices[7]) (cert_member ScalarArchive.ScalarNine025.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine025.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_24 (b:ℕ) (mem:b∈[28903, 29055, 29793, 30201, 30841, 31201, 31999, 32103]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine026.prices[1]) (cert_member ScalarArchive.ScalarNine026.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine026.prices[3]) (cert_member ScalarArchive.ScalarNine026.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine026.prices[5]) (cert_member ScalarArchive.ScalarNine026.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine026.prices[7]) (cert_member ScalarArchive.ScalarNine026.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine027.prices[1]) (cert_member ScalarArchive.ScalarNine027.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine027.prices[3]) (cert_member ScalarArchive.ScalarNine027.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine027.prices[5]) (cert_member ScalarArchive.ScalarNine027.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine027.prices[7]) (cert_member ScalarArchive.ScalarNine027.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine027.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_32 (b:ℕ) (mem:b∈[41721, 41825, 42623, 42983, 43623, 44031, 44769, 44921]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine028.prices[1]) (cert_member ScalarArchive.ScalarNine028.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine028.prices[3]) (cert_member ScalarArchive.ScalarNine028.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine028.prices[5]) (cert_member ScalarArchive.ScalarNine028.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine028.prices[7]) (cert_member ScalarArchive.ScalarNine028.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine029.prices[1]) (cert_member ScalarArchive.ScalarNine029.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine029.prices[3]) (cert_member ScalarArchive.ScalarNine029.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine029.prices[5]) (cert_member ScalarArchive.ScalarNine029.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine029.prices[7]) (cert_member ScalarArchive.ScalarNine029.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine029.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_40 (b:ℕ) (mem:b∈[45311, 45415, 46201, 46561, 47201, 47609, 48359, 48511]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarNine030.prices[1]) (cert_member ScalarArchive.ScalarNine030.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine030.prices[3]) (cert_member ScalarArchive.ScalarNine030.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine030.prices[5]) (cert_member ScalarArchive.ScalarNine030.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine030.prices[7]) (cert_member ScalarArchive.ScalarNine030.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine031.prices[1]) (cert_member ScalarArchive.ScalarNine031.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine031.prices[3]) (cert_member ScalarArchive.ScalarNine031.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine031.prices[5]) (cert_member ScalarArchive.ScalarNine031.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarNine031.prices[7]) (cert_member ScalarArchive.ScalarNine031.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine031.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_48 (b:ℕ) (mem:b∈[49176, 49536, 50334, 50438, 51334, 51486, 52224, 52632]) :
    ScalarClaim index 12 b (lower12 b) := by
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

private theorem classify12_56 (b:ℕ) (mem:b∈[53790, 54150, 54936, 55040, 55936, 56088, 56838, 57246]) :
    ScalarClaim index 12 b (lower12 b) := by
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

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 408, 1158, 1310, 2206, 2310, 3096, 3456] ∨ b∈[4614, 5022, 5760, 5912, 6808, 6912, 7710, 8070] ∨ b∈[25313, 25465, 26215, 26623, 27263, 27623, 28409, 28513] ∨ b∈[28903, 29055, 29793, 30201, 30841, 31201, 31999, 32103] ∨ b∈[41721, 41825, 42623, 42983, 43623, 44031, 44769, 44921] ∨ b∈[45311, 45415, 46201, 46561, 47201, 47609, 48359, 48511] ∨ b∈[49176, 49536, 50334, 50438, 51334, 51486, 52224, 52632] ∨ b∈[53790, 54150, 54936, 55040, 55936, 56088, 56838, 57246] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify12_0 b e
  · exact classify12_8 b e
  · exact classify12_16 b e
  · exact classify12_24 b e
  · exact classify12_32 b e
  · exact classify12_40 b e
  · exact classify12_48 b e
  · exact classify12_56 b e

end Binary57.LocalPrices.FamilyNine00
