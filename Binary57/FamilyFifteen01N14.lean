import Binary57.FamilyFifteen01Index
import Binary57.ScalarFifteen025
import Binary57.ScalarFifteen026
import Binary57.ScalarFifteen027
import Binary57.ScalarFifteen028
import Binary57.ScalarFifteen029
import Binary57.ScalarFifteen030
import Binary57.ScalarFifteen031
import Binary57.ScalarFifteen032
import Binary57.ScalarFifteen033
import Binary57.ScalarFifteen034
import Binary57.ScalarFifteen035
import Binary57.ScalarFifteen036
import Binary57.ScalarFifteen037
import Binary57.ScalarFifteen038
import Binary57.ScalarFifteen039
namespace Binary57.LocalPrices.FamilyFifteen01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(448,16), (1480,18), (2064,18), (2512,18), (3096,16), (3544,16), (4128,14), (4576,16), (5160,14), (5608,12), (6192,14), (6640,12), (7224,14), (7672,16), (8668,18), (9684,22), (10252,18), (10700,22), (11268,20), (11716,18), (12348,14), (12796,16), (13364,14), (13812,16), (14380,14), (14828,16), (15396,14), (15844,16), (50112,16), (50696,14), (51144,14), (51728,14), (52176,14), (52760,16), (54824,14), (55272,14), (55856,14), (56304,14), (56888,16), (57336,16), (58332,16), (58900,14), (59348,14), (59916,14), (60364,14), (60932,16), (63028,14), (63476,14), (64044,14), (64492,14), (65060,16), (65508,16)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 448, 1032, 1480, 2064, 2512, 3096, 3544]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen025.prices[1]) (cert_member ScalarArchive.ScalarFifteen025.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen030.prices[0]) (cert_member ScalarArchive.ScalarFifteen030.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen025.prices[4]) (cert_member ScalarArchive.ScalarFifteen025.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen027.prices[6]) (cert_member ScalarArchive.ScalarFifteen027.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen028.prices[6]) (cert_member ScalarArchive.ScalarFifteen028.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen029.prices[0]) (cert_member ScalarArchive.ScalarFifteen029.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen029.prices[2]) (cert_member ScalarArchive.ScalarFifteen029.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen029.prices[4]) (cert_member ScalarArchive.ScalarFifteen029.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen029.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[4128, 4576, 5160, 5608, 6192, 6640, 7224, 7672]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen029.prices[6]) (cert_member ScalarArchive.ScalarFifteen029.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen029.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen030.prices[2]) (cert_member ScalarArchive.ScalarFifteen030.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen031.prices[3]) (cert_member ScalarArchive.ScalarFifteen031.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen033.prices[4]) (cert_member ScalarArchive.ScalarFifteen033.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen036.prices[2]) (cert_member ScalarArchive.ScalarFifteen036.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen038.prices[2]) (cert_member ScalarArchive.ScalarFifteen038.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen038.prices[4]) (cert_member ScalarArchive.ScalarFifteen038.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen038.prices[6]) (cert_member ScalarArchive.ScalarFifteen038.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen038.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_16 (b:ℕ) (mem:b∈[8220, 8668, 9236, 9684, 10252, 10700, 11268, 11716]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen038.prices[7]) (cert_member ScalarArchive.ScalarFifteen038.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen039.prices[1]) (cert_member ScalarArchive.ScalarFifteen039.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen039.prices[2]) (cert_member ScalarArchive.ScalarFifteen039.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen039.prices[4]) (cert_member ScalarArchive.ScalarFifteen039.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen025.prices[3]) (cert_member ScalarArchive.ScalarFifteen025.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen025.prices[6]) (cert_member ScalarArchive.ScalarFifteen025.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen026.prices[0]) (cert_member ScalarArchive.ScalarFifteen026.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen026.prices[2]) (cert_member ScalarArchive.ScalarFifteen026.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen026.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_24 (b:ℕ) (mem:b∈[12348, 12796, 13364, 13812, 14380, 14828, 15396, 15844]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen026.prices[4]) (cert_member ScalarArchive.ScalarFifteen026.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen026.prices[6]) (cert_member ScalarArchive.ScalarFifteen026.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen026.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen027.prices[0]) (cert_member ScalarArchive.ScalarFifteen027.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen027.prices[2]) (cert_member ScalarArchive.ScalarFifteen027.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen027.prices[4]) (cert_member ScalarArchive.ScalarFifteen027.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen027.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen028.prices[0]) (cert_member ScalarArchive.ScalarFifteen028.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen028.prices[2]) (cert_member ScalarArchive.ScalarFifteen028.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen028.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen028.prices[4]) (cert_member ScalarArchive.ScalarFifteen028.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen028.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_32 (b:ℕ) (mem:b∈[49664, 50112, 50696, 51144, 51728, 52176, 52760, 53208]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen030.prices[3]) (cert_member ScalarArchive.ScalarFifteen030.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen030.prices[5]) (cert_member ScalarArchive.ScalarFifteen030.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen030.prices[7]) (cert_member ScalarArchive.ScalarFifteen030.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen030.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen031.prices[1]) (cert_member ScalarArchive.ScalarFifteen031.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen031.prices[5]) (cert_member ScalarArchive.ScalarFifteen031.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen031.prices[7]) (cert_member ScalarArchive.ScalarFifteen031.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen031.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen032.prices[1]) (cert_member ScalarArchive.ScalarFifteen032.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen032.prices[2]) (cert_member ScalarArchive.ScalarFifteen032.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen032.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_40 (b:ℕ) (mem:b∈[53792, 54240, 54824, 55272, 55856, 56304, 56888, 57336]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen032.prices[3]) (cert_member ScalarArchive.ScalarFifteen032.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen032.prices[4]) (cert_member ScalarArchive.ScalarFifteen032.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen032.prices[6]) (cert_member ScalarArchive.ScalarFifteen032.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen033.prices[0]) (cert_member ScalarArchive.ScalarFifteen033.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen033.prices[2]) (cert_member ScalarArchive.ScalarFifteen033.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen033.prices[6]) (cert_member ScalarArchive.ScalarFifteen033.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen034.prices[0]) (cert_member ScalarArchive.ScalarFifteen034.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen034.prices[2]) (cert_member ScalarArchive.ScalarFifteen034.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen034.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_48 (b:ℕ) (mem:b∈[57884, 58332, 58900, 59348, 59916, 60364, 60932, 61380]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen034.prices[3]) (cert_member ScalarArchive.ScalarFifteen034.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen034.prices[5]) (cert_member ScalarArchive.ScalarFifteen034.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen034.prices[7]) (cert_member ScalarArchive.ScalarFifteen034.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen035.prices[1]) (cert_member ScalarArchive.ScalarFifteen035.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen035.prices[3]) (cert_member ScalarArchive.ScalarFifteen035.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen035.prices[5]) (cert_member ScalarArchive.ScalarFifteen035.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen035.prices[7]) (cert_member ScalarArchive.ScalarFifteen035.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen036.prices[0]) (cert_member ScalarArchive.ScalarFifteen036.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen036.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_56 (b:ℕ) (mem:b∈[62012, 62460, 63028, 63476, 64044, 64492, 65060, 65508]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen036.prices[3]) (cert_member ScalarArchive.ScalarFifteen036.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen036.prices[4]) (cert_member ScalarArchive.ScalarFifteen036.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen036.prices[6]) (cert_member ScalarArchive.ScalarFifteen036.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen037.prices[0]) (cert_member ScalarArchive.ScalarFifteen037.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen037.prices[2]) (cert_member ScalarArchive.ScalarFifteen037.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen037.prices[4]) (cert_member ScalarArchive.ScalarFifteen037.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen037.prices[6]) (cert_member ScalarArchive.ScalarFifteen037.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen038.prices[0]) (cert_member ScalarArchive.ScalarFifteen038.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen038.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 448, 1032, 1480, 2064, 2512, 3096, 3544] ∨ b∈[4128, 4576, 5160, 5608, 6192, 6640, 7224, 7672] ∨ b∈[8220, 8668, 9236, 9684, 10252, 10700, 11268, 11716] ∨ b∈[12348, 12796, 13364, 13812, 14380, 14828, 15396, 15844] ∨ b∈[49664, 50112, 50696, 51144, 51728, 52176, 52760, 53208] ∨ b∈[53792, 54240, 54824, 55272, 55856, 56304, 56888, 57336] ∨ b∈[57884, 58332, 58900, 59348, 59916, 60364, 60932, 61380] ∨ b∈[62012, 62460, 63028, 63476, 64044, 64492, 65060, 65508] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify14_0 b e
  · exact classify14_8 b e
  · exact classify14_16 b e
  · exact classify14_24 b e
  · exact classify14_32 b e
  · exact classify14_40 b e
  · exact classify14_48 b e
  · exact classify14_56 b e

end Binary57.LocalPrices.FamilyFifteen01
