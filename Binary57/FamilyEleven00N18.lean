import Binary57.FamilyEleven00Index
import Binary57.ScalarEleven032
import Binary57.ScalarEleven033
import Binary57.ScalarEleven034
import Binary57.ScalarEleven035
import Binary57.ScalarEleven036
import Binary57.ScalarEleven037
import Binary57.ScalarEleven038
import Binary57.ScalarEleven039
import Binary57.ScalarEleven040
import Binary57.ScalarEleven041
namespace Binary57.LocalPrices.FamilyEleven00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors18 : List (ℕ × ℤ) := [(0,14), (1224,18), (1992,12), (6960,16), (7416,12), (8184,16), (25392,18), (25848,12), (30720,16), (31944,16), (32712,12), (42586,12), (47522,12), (50538,12), (55954,12)]
def lower18 (b:ℕ):ℤ:=((survivors18.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive18 : ∀ b∈data.masks,lower18 b≤data.budget 18→b∈survivors18.map Prod.fst :=
  by decide +kernel

private theorem classify18_0 (b:ℕ) (mem:b∈[0, 768, 1224, 1992, 6192, 6960, 7416, 8184]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven032.prices[5]) (cert_member ScalarArchive.ScalarEleven032.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven041.prices[2]) (cert_member ScalarArchive.ScalarEleven041.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven033.prices[0]) (cert_member ScalarArchive.ScalarEleven033.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven034.prices[1]) (cert_member ScalarArchive.ScalarEleven034.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven040.prices[1]) (cert_member ScalarArchive.ScalarEleven040.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven040.prices[7]) (cert_member ScalarArchive.ScalarEleven040.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven041.prices[1]) (cert_member ScalarArchive.ScalarEleven041.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven041.prices[4]) (cert_member ScalarArchive.ScalarEleven041.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven041.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_8 (b:ℕ) (mem:b∈[8286, 9054, 9366, 10134, 14446, 15214, 15526, 16294]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven041.prices[5]) (cert_member ScalarArchive.ScalarEleven041.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven041.prices[6]) (cert_member ScalarArchive.ScalarEleven041.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven032.prices[6]) (cert_member ScalarArchive.ScalarEleven032.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven032.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven033.prices[1]) (cert_member ScalarArchive.ScalarEleven033.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven033.prices[2]) (cert_member ScalarArchive.ScalarEleven033.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven033.prices[3]) (cert_member ScalarArchive.ScalarEleven033.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven033.prices[4]) (cert_member ScalarArchive.ScalarEleven033.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven033.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_16 (b:ℕ) (mem:b∈[16494, 17262, 17574, 18342, 22622, 23390, 23702, 24470]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven033.prices[5]) (cert_member ScalarArchive.ScalarEleven033.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven033.prices[6]) (cert_member ScalarArchive.ScalarEleven033.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven033.prices[7]) (cert_member ScalarArchive.ScalarEleven033.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven033.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven034.prices[2]) (cert_member ScalarArchive.ScalarEleven034.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven034.prices[3]) (cert_member ScalarArchive.ScalarEleven034.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven034.prices[4]) (cert_member ScalarArchive.ScalarEleven034.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven034.prices[5]) (cert_member ScalarArchive.ScalarEleven034.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven034.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_24 (b:ℕ) (mem:b∈[24624, 25392, 25848, 26616, 30720, 31488, 31944, 32712]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven034.prices[6]) (cert_member ScalarArchive.ScalarEleven034.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven034.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven035.prices[0]) (cert_member ScalarArchive.ScalarEleven035.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven035.prices[2]) (cert_member ScalarArchive.ScalarEleven035.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven035.prices[3]) (cert_member ScalarArchive.ScalarEleven035.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven035.prices[5]) (cert_member ScalarArchive.ScalarEleven035.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven035.prices[6]) (cert_member ScalarArchive.ScalarEleven035.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven035.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven036.prices[0]) (cert_member ScalarArchive.ScalarEleven036.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven036.prices[2]) (cert_member ScalarArchive.ScalarEleven036.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven036.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_32 (b:ℕ) (mem:b∈[33228, 33484, 34052, 34308, 39420, 39676, 40244, 40500]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven036.prices[3]) (cert_member ScalarArchive.ScalarEleven036.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven036.prices[4]) (cert_member ScalarArchive.ScalarEleven036.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven036.prices[5]) (cert_member ScalarArchive.ScalarEleven036.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven036.prices[6]) (cert_member ScalarArchive.ScalarEleven036.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven036.prices[7]) (cert_member ScalarArchive.ScalarEleven036.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven036.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven037.prices[0]) (cert_member ScalarArchive.ScalarEleven037.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)
  · exact ScalarClaim.base (by decide +kernel)

private theorem classify18_40 (b:ℕ) (mem:b∈[41362, 41618, 42330, 42586, 47522, 47778, 48490, 48746]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven037.prices[1]) (cert_member ScalarArchive.ScalarEleven037.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven037.prices[2]) (cert_member ScalarArchive.ScalarEleven037.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven037.prices[3]) (cert_member ScalarArchive.ScalarEleven037.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven037.prices[5]) (cert_member ScalarArchive.ScalarEleven037.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven037.prices[7]) (cert_member ScalarArchive.ScalarEleven037.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven037.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven038.prices[0]) (cert_member ScalarArchive.ScalarEleven038.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven038.prices[1]) (cert_member ScalarArchive.ScalarEleven038.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven038.prices[2]) (cert_member ScalarArchive.ScalarEleven038.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven038.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_48 (b:ℕ) (mem:b∈[49570, 49826, 50538, 50794, 55698, 55954, 56666, 56922]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven038.prices[3]) (cert_member ScalarArchive.ScalarEleven038.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven038.prices[4]) (cert_member ScalarArchive.ScalarEleven038.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven038.prices[6]) (cert_member ScalarArchive.ScalarEleven038.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven038.prices[7]) (cert_member ScalarArchive.ScalarEleven038.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven038.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven039.prices[0]) (cert_member ScalarArchive.ScalarEleven039.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven039.prices[2]) (cert_member ScalarArchive.ScalarEleven039.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven039.prices[3]) (cert_member ScalarArchive.ScalarEleven039.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven039.prices[4]) (cert_member ScalarArchive.ScalarEleven039.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven039.checked) (by decide +kernel) (by decide +kernel)

private theorem classify18_56 (b:ℕ) (mem:b∈[57852, 58108, 58676, 58932, 63948, 64204, 64772, 65028]) :
    ScalarClaim index 18 b (lower18 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven039.prices[5]) (cert_member ScalarArchive.ScalarEleven039.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven039.prices[6]) (cert_member ScalarArchive.ScalarEleven039.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven039.prices[7]) (cert_member ScalarArchive.ScalarEleven039.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven040.prices[0]) (cert_member ScalarArchive.ScalarEleven040.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven040.prices[2]) (cert_member ScalarArchive.ScalarEleven040.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven040.prices[3]) (cert_member ScalarArchive.ScalarEleven040.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven040.prices[4]) (cert_member ScalarArchive.ScalarEleven040.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven040.prices[5]) (cert_member ScalarArchive.ScalarEleven040.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven040.checked) (by decide +kernel) (by decide +kernel)

theorem classify18 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 18 b (lower18 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 768, 1224, 1992, 6192, 6960, 7416, 8184] ∨ b∈[8286, 9054, 9366, 10134, 14446, 15214, 15526, 16294] ∨ b∈[16494, 17262, 17574, 18342, 22622, 23390, 23702, 24470] ∨ b∈[24624, 25392, 25848, 26616, 30720, 31488, 31944, 32712] ∨ b∈[33228, 33484, 34052, 34308, 39420, 39676, 40244, 40500] ∨ b∈[41362, 41618, 42330, 42586, 47522, 47778, 48490, 48746] ∨ b∈[49570, 49826, 50538, 50794, 55698, 55954, 56666, 56922] ∨ b∈[57852, 58108, 58676, 58932, 63948, 64204, 64772, 65028] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify18_0 b e
  · exact classify18_8 b e
  · exact classify18_16 b e
  · exact classify18_24 b e
  · exact classify18_32 b e
  · exact classify18_40 b e
  · exact classify18_48 b e
  · exact classify18_56 b e

end Binary57.LocalPrices.FamilyEleven00
