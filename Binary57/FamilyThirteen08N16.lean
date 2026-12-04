import Binary57.FamilyThirteen08Index
import Binary57.ScalarThirteen067
import Binary57.ScalarThirteen068
import Binary57.ScalarThirteen069
import Binary57.ScalarThirteen070
namespace Binary57.LocalPrices.FamilyThirteen08
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors16 : List (ℕ × ℤ) := [(9831,15), (14951,15), (15459,16), (17067,21), (17583,16), (33075,16), (39735,21), (58363,21), (63999,16), (65531,21)]
def lower16 (b:ℕ):ℤ:=((survivors16.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive16 : ∀ b∈data.masks,lower16 b≤data.budget 16→b∈survivors16.map Prod.fst :=
  by decide +kernel

private theorem classify16_0 (b:ℕ) (mem:b∈[0, 1540, 6660, 7168, 8291, 9831, 14951, 15459]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen070.prices[3]) (cert_member ScalarArchive.ScalarThirteen070.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen070.prices[5]) (cert_member ScalarArchive.ScalarThirteen070.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen067.prices[5]) (cert_member ScalarArchive.ScalarThirteen067.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen067.prices[7]) (cert_member ScalarArchive.ScalarThirteen067.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen067.checked) (by decide +kernel) (by decide +kernel)

private theorem classify16_8 (b:ℕ) (mem:b∈[17067, 17583, 22703, 24235, 25288, 25804, 30924, 32456]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen068.prices[1]) (cert_member ScalarArchive.ScalarThirteen068.prices ⟨1,by decide⟩ ScalarArchive.ScalarThirteen068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen068.prices[3]) (cert_member ScalarArchive.ScalarThirteen068.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen068.prices[4]) (cert_member ScalarArchive.ScalarThirteen068.prices ⟨4,by decide⟩ ScalarArchive.ScalarThirteen068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen068.prices[5]) (cert_member ScalarArchive.ScalarThirteen068.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify16_16 (b:ℕ) (mem:b∈[33075, 34615, 39735, 40243, 41296, 42836, 47956, 48464]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen068.prices[7]) (cert_member ScalarArchive.ScalarThirteen068.prices ⟨7,by decide⟩ ScalarArchive.ScalarThirteen068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen069.prices[0]) (cert_member ScalarArchive.ScalarThirteen069.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen069.prices[2]) (cert_member ScalarArchive.ScalarThirteen069.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen069.prices[3]) (cert_member ScalarArchive.ScalarThirteen069.prices ⟨3,by decide⟩ ScalarArchive.ScalarThirteen069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)

private theorem classify16_24 (b:ℕ) (mem:b∈[50072, 50588, 55708, 57240, 58363, 58879, 63999, 65531]) :
    ScalarClaim index 16 b (lower16 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.wrong_origin (by decide) (by decide)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen069.prices[5]) (cert_member ScalarArchive.ScalarThirteen069.prices ⟨5,by decide⟩ ScalarArchive.ScalarThirteen069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarThirteen069.prices[6]) (cert_member ScalarArchive.ScalarThirteen069.prices ⟨6,by decide⟩ ScalarArchive.ScalarThirteen069.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen070.prices[0]) (cert_member ScalarArchive.ScalarThirteen070.prices ⟨0,by decide⟩ ScalarArchive.ScalarThirteen070.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarThirteen070.prices[2]) (cert_member ScalarArchive.ScalarThirteen070.prices ⟨2,by decide⟩ ScalarArchive.ScalarThirteen070.checked) (by decide +kernel) (by decide +kernel)

theorem classify16 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 16 b (lower16 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 1540, 6660, 7168, 8291, 9831, 14951, 15459] ∨ b∈[17067, 17583, 22703, 24235, 25288, 25804, 30924, 32456] ∨ b∈[33075, 34615, 39735, 40243, 41296, 42836, 47956, 48464] ∨ b∈[50072, 50588, 55708, 57240, 58363, 58879, 63999, 65531] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify16_0 b e
  · exact classify16_8 b e
  · exact classify16_16 b e
  · exact classify16_24 b e

end Binary57.LocalPrices.FamilyThirteen08
