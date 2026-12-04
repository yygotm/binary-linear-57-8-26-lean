import Binary57.FamilyEleven00Index
import Binary57.ScalarEleven020
import Binary57.ScalarEleven021
import Binary57.ScalarEleven022
import Binary57.ScalarEleven023
import Binary57.ScalarEleven024
import Binary57.ScalarEleven025
import Binary57.ScalarEleven026
import Binary57.ScalarEleven027
import Binary57.ScalarEleven028
import Binary57.ScalarEleven029
import Binary57.ScalarEleven030
import Binary57.ScalarEleven031
import Binary57.ScalarEleven032
namespace Binary57.LocalPrices.FamilyEleven00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,7), (768,14), (1224,12), (1992,16), (6192,14), (6960,12), (7416,16), (8184,12), (9366,12), (15526,12), (17574,12), (23702,12), (24624,14), (25392,12), (25848,16), (26616,18), (30720,12), (31488,14), (31944,12), (32712,16), (41618,14), (42586,16), (47522,16), (48490,14), (49570,14), (50538,16), (55954,16), (56922,14), (63948,12), (64204,12)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 768, 1224, 1992, 6192, 6960, 7416, 8184]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven020.prices[7]) (cert_member ScalarArchive.ScalarEleven020.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven031.prices[5]) (cert_member ScalarArchive.ScalarEleven031.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven021.prices[2]) (cert_member ScalarArchive.ScalarEleven021.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven022.prices[6]) (cert_member ScalarArchive.ScalarEleven022.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven030.prices[1]) (cert_member ScalarArchive.ScalarEleven030.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven031.prices[1]) (cert_member ScalarArchive.ScalarEleven031.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven031.prices[3]) (cert_member ScalarArchive.ScalarEleven031.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven031.prices[7]) (cert_member ScalarArchive.ScalarEleven031.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven031.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[8286, 9054, 9366, 10134, 14446, 15214, 15526, 16294]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven032.prices[0]) (cert_member ScalarArchive.ScalarEleven032.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven032.prices[1]) (cert_member ScalarArchive.ScalarEleven032.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven032.prices[3]) (cert_member ScalarArchive.ScalarEleven032.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven021.prices[0]) (cert_member ScalarArchive.ScalarEleven021.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven021.prices[3]) (cert_member ScalarArchive.ScalarEleven021.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven021.prices[4]) (cert_member ScalarArchive.ScalarEleven021.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven021.prices[6]) (cert_member ScalarArchive.ScalarEleven021.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven021.prices[7]) (cert_member ScalarArchive.ScalarEleven021.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven021.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_16 (b:ℕ) (mem:b∈[16494, 17262, 17574, 18342, 22622, 23390, 23702, 24470]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven022.prices[0]) (cert_member ScalarArchive.ScalarEleven022.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven022.prices[1]) (cert_member ScalarArchive.ScalarEleven022.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven022.prices[3]) (cert_member ScalarArchive.ScalarEleven022.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven022.prices[4]) (cert_member ScalarArchive.ScalarEleven022.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven022.prices[7]) (cert_member ScalarArchive.ScalarEleven022.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven023.prices[0]) (cert_member ScalarArchive.ScalarEleven023.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven023.prices[2]) (cert_member ScalarArchive.ScalarEleven023.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven023.prices[3]) (cert_member ScalarArchive.ScalarEleven023.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven023.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_24 (b:ℕ) (mem:b∈[24624, 25392, 25848, 26616, 30720, 31488, 31944, 32712]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven023.prices[5]) (cert_member ScalarArchive.ScalarEleven023.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven023.prices[7]) (cert_member ScalarArchive.ScalarEleven023.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven024.prices[1]) (cert_member ScalarArchive.ScalarEleven024.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven024.prices[3]) (cert_member ScalarArchive.ScalarEleven024.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven024.prices[5]) (cert_member ScalarArchive.ScalarEleven024.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven024.prices[7]) (cert_member ScalarArchive.ScalarEleven024.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven025.prices[1]) (cert_member ScalarArchive.ScalarEleven025.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven025.prices[3]) (cert_member ScalarArchive.ScalarEleven025.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven025.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_32 (b:ℕ) (mem:b∈[33228, 33484, 34052, 34308, 39420, 39676, 40244, 40500]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven025.prices[4]) (cert_member ScalarArchive.ScalarEleven025.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven025.prices[5]) (cert_member ScalarArchive.ScalarEleven025.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven025.prices[6]) (cert_member ScalarArchive.ScalarEleven025.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven025.prices[7]) (cert_member ScalarArchive.ScalarEleven025.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven026.prices[0]) (cert_member ScalarArchive.ScalarEleven026.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven026.prices[1]) (cert_member ScalarArchive.ScalarEleven026.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven026.prices[2]) (cert_member ScalarArchive.ScalarEleven026.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven026.prices[3]) (cert_member ScalarArchive.ScalarEleven026.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven026.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_40 (b:ℕ) (mem:b∈[41362, 41618, 42330, 42586, 47522, 47778, 48490, 48746]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven026.prices[4]) (cert_member ScalarArchive.ScalarEleven026.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven026.prices[6]) (cert_member ScalarArchive.ScalarEleven026.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven026.prices[7]) (cert_member ScalarArchive.ScalarEleven026.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven027.prices[1]) (cert_member ScalarArchive.ScalarEleven027.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven027.prices[3]) (cert_member ScalarArchive.ScalarEleven027.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven027.prices[4]) (cert_member ScalarArchive.ScalarEleven027.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven027.prices[6]) (cert_member ScalarArchive.ScalarEleven027.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven027.prices[7]) (cert_member ScalarArchive.ScalarEleven027.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven027.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_48 (b:ℕ) (mem:b∈[49570, 49826, 50538, 50794, 55698, 55954, 56666, 56922]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven028.prices[1]) (cert_member ScalarArchive.ScalarEleven028.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven028.prices[2]) (cert_member ScalarArchive.ScalarEleven028.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven028.prices[4]) (cert_member ScalarArchive.ScalarEleven028.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven028.prices[5]) (cert_member ScalarArchive.ScalarEleven028.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven028.prices[6]) (cert_member ScalarArchive.ScalarEleven028.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven029.prices[0]) (cert_member ScalarArchive.ScalarEleven029.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven029.prices[1]) (cert_member ScalarArchive.ScalarEleven029.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven029.prices[3]) (cert_member ScalarArchive.ScalarEleven029.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven029.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_56 (b:ℕ) (mem:b∈[57852, 58108, 58676, 58932, 63948, 64204, 64772, 65028]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven029.prices[4]) (cert_member ScalarArchive.ScalarEleven029.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven029.prices[5]) (cert_member ScalarArchive.ScalarEleven029.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven029.prices[6]) (cert_member ScalarArchive.ScalarEleven029.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven029.prices[7]) (cert_member ScalarArchive.ScalarEleven029.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven030.prices[3]) (cert_member ScalarArchive.ScalarEleven030.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven030.prices[5]) (cert_member ScalarArchive.ScalarEleven030.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven030.prices[6]) (cert_member ScalarArchive.ScalarEleven030.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven030.prices[7]) (cert_member ScalarArchive.ScalarEleven030.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven030.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 768, 1224, 1992, 6192, 6960, 7416, 8184] ∨ b∈[8286, 9054, 9366, 10134, 14446, 15214, 15526, 16294] ∨ b∈[16494, 17262, 17574, 18342, 22622, 23390, 23702, 24470] ∨ b∈[24624, 25392, 25848, 26616, 30720, 31488, 31944, 32712] ∨ b∈[33228, 33484, 34052, 34308, 39420, 39676, 40244, 40500] ∨ b∈[41362, 41618, 42330, 42586, 47522, 47778, 48490, 48746] ∨ b∈[49570, 49826, 50538, 50794, 55698, 55954, 56666, 56922] ∨ b∈[57852, 58108, 58676, 58932, 63948, 64204, 64772, 65028] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify14_0 b e
  · exact classify14_8 b e
  · exact classify14_16 b e
  · exact classify14_24 b e
  · exact classify14_32 b e
  · exact classify14_40 b e
  · exact classify14_48 b e
  · exact classify14_56 b e

end Binary57.LocalPrices.FamilyEleven00
