import Binary57.FamilyEleven03Index
import Binary57.ScalarEleven057
import Binary57.ScalarEleven058
import Binary57.ScalarEleven059
import Binary57.ScalarEleven060
import Binary57.ScalarEleven061
import Binary57.ScalarEleven062
import Binary57.ScalarEleven063
namespace Binary57.LocalPrices.FamilyEleven03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,14), (887,19), (6263,19), (6912,16), (11775,25), (11912,20), (13704,20), (19780,20), (22084,16), (24763,19), (30924,16), (36036,20), (41275,19), (49536,16), (55936,20), (62472,16), (63359,19)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 887, 6263, 6912, 11775, 11912, 13704, 14079]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven057.prices[5]) (cert_member ScalarArchive.ScalarEleven057.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven063.prices[4]) (cert_member ScalarArchive.ScalarEleven063.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven062.prices[6]) (cert_member ScalarArchive.ScalarEleven062.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven063.prices[2]) (cert_member ScalarArchive.ScalarEleven063.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven057.prices[7]) (cert_member ScalarArchive.ScalarEleven057.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven058.prices[1]) (cert_member ScalarArchive.ScalarEleven058.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven058.prices[3]) (cert_member ScalarArchive.ScalarEleven058.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven058.prices[4]) (cert_member ScalarArchive.ScalarEleven058.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven058.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[19780, 20019, 21811, 22084, 24763, 25548, 30924, 31675]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven058.prices[6]) (cert_member ScalarArchive.ScalarEleven058.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven058.prices[7]) (cert_member ScalarArchive.ScalarEleven058.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven059.prices[0]) (cert_member ScalarArchive.ScalarEleven059.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven059.prices[2]) (cert_member ScalarArchive.ScalarEleven059.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven059.prices[4]) (cert_member ScalarArchive.ScalarEleven059.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven059.prices[5]) (cert_member ScalarArchive.ScalarEleven059.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven059.prices[7]) (cert_member ScalarArchive.ScalarEleven059.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven060.prices[0]) (cert_member ScalarArchive.ScalarEleven060.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven060.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_16 (b:ℕ) (mem:b∈[36036, 36787, 38067, 38852, 41275, 41548, 47436, 47675]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven060.prices[2]) (cert_member ScalarArchive.ScalarEleven060.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven060.prices[3]) (cert_member ScalarArchive.ScalarEleven060.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven060.prices[4]) (cert_member ScalarArchive.ScalarEleven060.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven060.prices[5]) (cert_member ScalarArchive.ScalarEleven060.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven060.prices[7]) (cert_member ScalarArchive.ScalarEleven060.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven061.prices[0]) (cert_member ScalarArchive.ScalarEleven061.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven061.prices[1]) (cert_member ScalarArchive.ScalarEleven061.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven061.prices[2]) (cert_member ScalarArchive.ScalarEleven061.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven061.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_24 (b:ℕ) (mem:b∈[49536, 49911, 55799, 55936, 60543, 61192, 62472, 63359]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven061.prices[4]) (cert_member ScalarArchive.ScalarEleven061.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven061.prices[5]) (cert_member ScalarArchive.ScalarEleven061.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven061.prices[6]) (cert_member ScalarArchive.ScalarEleven061.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven062.prices[0]) (cert_member ScalarArchive.ScalarEleven062.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven062.prices[1]) (cert_member ScalarArchive.ScalarEleven062.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven062.prices[2]) (cert_member ScalarArchive.ScalarEleven062.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven062.prices[4]) (cert_member ScalarArchive.ScalarEleven062.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven063.prices[0]) (cert_member ScalarArchive.ScalarEleven063.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven063.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 887, 6263, 6912, 11775, 11912, 13704, 14079] ∨ b∈[19780, 20019, 21811, 22084, 24763, 25548, 30924, 31675] ∨ b∈[36036, 36787, 38067, 38852, 41275, 41548, 47436, 47675] ∨ b∈[49536, 49911, 55799, 55936, 60543, 61192, 62472, 63359] := by decide +kernel
  rcases cover b mem with e | e | e | e
  · exact classify14_0 b e
  · exact classify14_8 b e
  · exact classify14_16 b e
  · exact classify14_24 b e

end Binary57.LocalPrices.FamilyEleven03
