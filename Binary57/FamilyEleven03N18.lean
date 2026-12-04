import Binary57.FamilyEleven03Index
import Binary57.ScalarEleven063
import Binary57.ScalarEleven064
import Binary57.ScalarEleven065
import Binary57.ScalarEleven066
import Binary57.ScalarEleven067
namespace Binary57.LocalPrices.FamilyEleven03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors18 : List (ℕ × ℤ) := [(0,22), (11775,17), (11912,15), (13704,15), (19780,15), (36036,15), (55936,15)]
def lower18 (b:ℕ):ℤ:=((survivors18.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive18 : ∀ b∈data.masks,lower18 b≤data.budget 18→b∈survivors18.map Prod.fst :=
  by decide +kernel

private theorem classify18_0 (b:ℕ) (mem:b∈[0, 887, 6263, 6912, 11775, 11912, 13704, 14079]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven063.prices[6]) (cert_member ScalarArchive.ScalarEleven063.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven067.prices[6]) (cert_member ScalarArchive.ScalarEleven067.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven067.prices[3]) (cert_member ScalarArchive.ScalarEleven067.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven067.prices[5]) (cert_member ScalarArchive.ScalarEleven067.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven064.prices[0]) (cert_member ScalarArchive.ScalarEleven064.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven064.prices[2]) (cert_member ScalarArchive.ScalarEleven064.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven064.prices[4]) (cert_member ScalarArchive.ScalarEleven064.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven064.prices[5]) (cert_member ScalarArchive.ScalarEleven064.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven064.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_8 (b:ℕ) (mem:b∈[19780, 20019, 21811, 22084, 24763, 25548, 30924, 31675]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven064.prices[7]) (cert_member ScalarArchive.ScalarEleven064.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven065.prices[0]) (cert_member ScalarArchive.ScalarEleven065.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven065.prices[1]) (cert_member ScalarArchive.ScalarEleven065.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven065.prices[2]) (cert_member ScalarArchive.ScalarEleven065.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven065.prices[3]) (cert_member ScalarArchive.ScalarEleven065.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven065.prices[4]) (cert_member ScalarArchive.ScalarEleven065.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven065.prices[5]) (cert_member ScalarArchive.ScalarEleven065.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven065.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_16 (b:ℕ) (mem:b∈[36036, 36787, 38067, 38852, 41275, 41548, 47436, 47675]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven065.prices[7]) (cert_member ScalarArchive.ScalarEleven065.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven066.prices[0]) (cert_member ScalarArchive.ScalarEleven066.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven066.prices[1]) (cert_member ScalarArchive.ScalarEleven066.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven066.prices[2]) (cert_member ScalarArchive.ScalarEleven066.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven066.prices[3]) (cert_member ScalarArchive.ScalarEleven066.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)

private theorem classify18_24 (b:ℕ) (mem:b∈[49536, 49911, 55799, 55936, 60543, 61192, 62472, 63359]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven066.prices[4]) (cert_member ScalarArchive.ScalarEleven066.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven066.prices[5]) (cert_member ScalarArchive.ScalarEleven066.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven066.prices[7]) (cert_member ScalarArchive.ScalarEleven066.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven067.prices[0]) (cert_member ScalarArchive.ScalarEleven067.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven067.prices[1]) (cert_member ScalarArchive.ScalarEleven067.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven067.prices[2]) (cert_member ScalarArchive.ScalarEleven067.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven067.prices[4]) (cert_member ScalarArchive.ScalarEleven067.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven067.checked) (by decide +kernel) (by decide +kernel)

theorem classify18 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 18 b (lower18 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 887, 6263, 6912, 11775, 11912, 13704, 14079] ∨ b∈[19780, 20019, 21811, 22084, 24763, 25548, 30924, 31675] ∨ b∈[36036, 36787, 38067, 38852, 41275, 41548, 47436, 47675] ∨ b∈[49536, 49911, 55799, 55936, 60543, 61192, 62472, 63359] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify18_0 b e
  · exact classify18_8 b e
  · exact classify18_16 b e
  · exact classify18_24 b e

end Binary57.LocalPrices.FamilyEleven03
