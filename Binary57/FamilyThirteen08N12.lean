import Binary57.FamilyThirteen08Index
import Binary57.ScalarThirteen063
import Binary57.ScalarThirteen064
import Binary57.ScalarThirteen065
import Binary57.ScalarThirteen066
import Binary57.ScalarThirteen067
namespace Binary57.LocalPrices.FamilyThirteen08
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors12 : List (ℕ × ℤ) := [(0,20), (1540,19), (6660,19), (7168,22), (25288,17), (25804,26), (30924,18), (41296,26), (47956,17), (48464,18), (50072,17), (50588,17), (55708,20), (57240,17)]
def lower12 (b:ℕ):ℤ:=((survivors12.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive12 : ∀ b∈data.masks,lower12 b≤data.budget 12→b∈survivors12.map Prod.fst :=
  by decide +kernel

private theorem classify12_0 (b:ℕ) (mem:b∈[0, 1540, 6660, 7168, 8291, 9831, 14951, 15459]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen063.prices[7]) (cert_member ScalarArchive.ScalarThirteen063.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen064.prices[1]) (cert_member ScalarArchive.ScalarThirteen064.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen067.prices[1]) (cert_member ScalarArchive.ScalarThirteen067.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen067.prices[3]) (cert_member ScalarArchive.ScalarThirteen067.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify12_8 (b:ℕ) (mem:b∈[17067, 17583, 22703, 24235, 25288, 25804, 30924, 32456]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen064.prices[3]) (cert_member ScalarArchive.ScalarThirteen064.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen064.prices[5]) (cert_member ScalarArchive.ScalarThirteen064.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen064.prices[7]) (cert_member ScalarArchive.ScalarThirteen064.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen065.prices[0]) (cert_member ScalarArchive.ScalarThirteen065.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen065.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_16 (b:ℕ) (mem:b∈[33075, 34615, 39735, 40243, 41296, 42836, 47956, 48464]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen065.prices[2]) (cert_member ScalarArchive.ScalarThirteen065.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen065.prices[3]) (cert_member ScalarArchive.ScalarThirteen065.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen065.prices[5]) (cert_member ScalarArchive.ScalarThirteen065.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen065.prices[7]) (cert_member ScalarArchive.ScalarThirteen065.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen065.checked) (by decide +kernel) (by decide +kernel)

private theorem classify12_24 (b:ℕ) (mem:b∈[50072, 50588, 55708, 57240, 58363, 58879, 63999, 65531]) :
    ScalarClaim index 12 b (lower12 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen066.prices[1]) (cert_member ScalarArchive.ScalarThirteen066.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen066.prices[3]) (cert_member ScalarArchive.ScalarThirteen066.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen066.prices[5]) (cert_member ScalarArchive.ScalarThirteen066.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen066.prices[7]) (cert_member ScalarArchive.ScalarThirteen066.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

theorem classify12 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 12 b (lower12 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 1540, 6660, 7168, 8291, 9831, 14951, 15459] ∨ b∈[17067, 17583, 22703, 24235, 25288, 25804, 30924, 32456] ∨ b∈[33075, 34615, 39735, 40243, 41296, 42836, 47956, 48464] ∨ b∈[50072, 50588, 55708, 57240, 58363, 58879, 63999, 65531] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify12_0 b e
  · exact classify12_8 b e
  · exact classify12_16 b e
  · exact classify12_24 b e

end Binary57.LocalPrices.FamilyThirteen08
