import Binary57.FamilyNine00Index
import Binary57.ScalarNine037
import Binary57.ScalarNine038
import Binary57.ScalarNine039
import Binary57.ScalarNine040
import Binary57.ScalarNine041
namespace Binary57.LocalPrices.FamilyNine00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors20 : List (ℕ × ℤ) := []
def lower20 (b:ℕ):ℤ:=((survivors20.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive20 : ∀ b∈data.masks,lower20 b≤data.budget 20→b∈survivors20.map Prod.fst :=
  by decide +kernel

private theorem classify20_0 (b:ℕ) (mem:b∈[0, 408, 1158, 1310, 2206, 2310, 3096, 3456]) :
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

private theorem classify20_8 (b:ℕ) (mem:b∈[4614, 5022, 5760, 5912, 6808, 6912, 7710, 8070]) :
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

private theorem classify20_16 (b:ℕ) (mem:b∈[25313, 25465, 26215, 26623, 27263, 27623, 28409, 28513]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine037.prices[7]) (cert_member ScalarArchive.ScalarNine037.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine038.prices[0]) (cert_member ScalarArchive.ScalarNine038.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine038.prices[1]) (cert_member ScalarArchive.ScalarNine038.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine038.prices[2]) (cert_member ScalarArchive.ScalarNine038.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine038.prices[3]) (cert_member ScalarArchive.ScalarNine038.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine038.prices[4]) (cert_member ScalarArchive.ScalarNine038.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine038.prices[5]) (cert_member ScalarArchive.ScalarNine038.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine038.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_24 (b:ℕ) (mem:b∈[28903, 29055, 29793, 30201, 30841, 31201, 31999, 32103]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine038.prices[6]) (cert_member ScalarArchive.ScalarNine038.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine038.prices[7]) (cert_member ScalarArchive.ScalarNine038.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine039.prices[0]) (cert_member ScalarArchive.ScalarNine039.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine039.prices[1]) (cert_member ScalarArchive.ScalarNine039.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine039.prices[2]) (cert_member ScalarArchive.ScalarNine039.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine039.prices[3]) (cert_member ScalarArchive.ScalarNine039.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine039.prices[4]) (cert_member ScalarArchive.ScalarNine039.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine039.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_32 (b:ℕ) (mem:b∈[41721, 41825, 42623, 42983, 43623, 44031, 44769, 44921]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine039.prices[5]) (cert_member ScalarArchive.ScalarNine039.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine039.prices[6]) (cert_member ScalarArchive.ScalarNine039.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine039.prices[7]) (cert_member ScalarArchive.ScalarNine039.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine040.prices[0]) (cert_member ScalarArchive.ScalarNine040.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine040.prices[1]) (cert_member ScalarArchive.ScalarNine040.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine040.prices[2]) (cert_member ScalarArchive.ScalarNine040.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine040.prices[3]) (cert_member ScalarArchive.ScalarNine040.prices ⟨3,by decide⟩ ScalarArchive.ScalarNine040.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_40 (b:ℕ) (mem:b∈[45311, 45415, 46201, 46561, 47201, 47609, 48359, 48511]) :
    ScalarClaim index 20 b (lower20 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarNine040.prices[4]) (cert_member ScalarArchive.ScalarNine040.prices ⟨4,by decide⟩ ScalarArchive.ScalarNine040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine040.prices[5]) (cert_member ScalarArchive.ScalarNine040.prices ⟨5,by decide⟩ ScalarArchive.ScalarNine040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine040.prices[6]) (cert_member ScalarArchive.ScalarNine040.prices ⟨6,by decide⟩ ScalarArchive.ScalarNine040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine040.prices[7]) (cert_member ScalarArchive.ScalarNine040.prices ⟨7,by decide⟩ ScalarArchive.ScalarNine040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine041.prices[0]) (cert_member ScalarArchive.ScalarNine041.prices ⟨0,by decide⟩ ScalarArchive.ScalarNine041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine041.prices[1]) (cert_member ScalarArchive.ScalarNine041.prices ⟨1,by decide⟩ ScalarArchive.ScalarNine041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarNine041.prices[2]) (cert_member ScalarArchive.ScalarNine041.prices ⟨2,by decide⟩ ScalarArchive.ScalarNine041.checked) (by decide +kernel) (by decide +kernel)

private theorem classify20_48 (b:ℕ) (mem:b∈[49176, 49536, 50334, 50438, 51334, 51486, 52224, 52632]) :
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

private theorem classify20_56 (b:ℕ) (mem:b∈[53790, 54150, 54936, 55040, 55936, 56088, 56838, 57246]) :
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
  have cover : ∀ b∈data.masks,b∈[0, 408, 1158, 1310, 2206, 2310, 3096, 3456] ∨ b∈[4614, 5022, 5760, 5912, 6808, 6912, 7710, 8070] ∨ b∈[25313, 25465, 26215, 26623, 27263, 27623, 28409, 28513] ∨ b∈[28903, 29055, 29793, 30201, 30841, 31201, 31999, 32103] ∨ b∈[41721, 41825, 42623, 42983, 43623, 44031, 44769, 44921] ∨ b∈[45311, 45415, 46201, 46561, 47201, 47609, 48359, 48511] ∨ b∈[49176, 49536, 50334, 50438, 51334, 51486, 52224, 52632] ∨ b∈[53790, 54150, 54936, 55040, 55936, 56088, 56838, 57246] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify20_0 b e
  · exact classify20_8 b e
  · exact classify20_16 b e
  · exact classify20_24 b e
  · exact classify20_32 b e
  · exact classify20_40 b e
  · exact classify20_48 b e
  · exact classify20_56 b e

end Binary57.LocalPrices.FamilyNine00
