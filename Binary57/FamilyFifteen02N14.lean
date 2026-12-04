import Binary57.FamilyFifteen02Index
import Binary57.ScalarFifteen039
import Binary57.ScalarFifteen040
import Binary57.ScalarFifteen041
import Binary57.ScalarFifteen042
import Binary57.ScalarFifteen043
import Binary57.ScalarFifteen044
import Binary57.ScalarFifteen045
import Binary57.ScalarFifteen046
import Binary57.ScalarFifteen047
import Binary57.ScalarFifteen048
import Binary57.ScalarFifteen049
import Binary57.ScalarFifteen050
import Binary57.ScalarFifteen051
import Binary57.ScalarFifteen052
import Binary57.ScalarFifteen053
import Binary57.ScalarFifteen054
namespace Binary57.LocalPrices.FamilyFifteen02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(768,16), (1224,20), (1992,18), (6192,14), (7416,18), (8286,14), (9366,14), (10134,14), (14446,14), (15214,14), (15526,12), (16294,14), (16494,14), (17574,14), (18342,14), (22622,14), (23390,14), (23702,12), (24470,14), (24624,16), (25392,20), (25848,18), (31488,22), (32712,18), (33228,14), (33484,14), (34052,14), (34308,14), (39420,14), (39676,14), (41362,14), (41618,22), (42330,14), (42586,18), (47522,18), (47778,14), (48490,22), (48746,14), (49570,22), (49826,14), (50538,18), (50794,14), (55698,14), (55954,18), (56666,14), (56922,22), (57852,14), (58108,14), (58676,14), (58932,14), (64772,14), (65028,14)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 768, 1224, 1992, 6192, 6960, 7416, 8184]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen039.prices[5]) (cert_member ScalarArchive.ScalarFifteen039.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen053.prices[2]) (cert_member ScalarArchive.ScalarFifteen053.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen040.prices[1]) (cert_member ScalarArchive.ScalarFifteen040.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen042.prices[2]) (cert_member ScalarArchive.ScalarFifteen042.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen051.prices[7]) (cert_member ScalarArchive.ScalarFifteen051.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen052.prices[6]) (cert_member ScalarArchive.ScalarFifteen052.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen053.prices[0]) (cert_member ScalarArchive.ScalarFifteen053.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen053.prices[3]) (cert_member ScalarArchive.ScalarFifteen053.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen053.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[8286, 9054, 9366, 10134, 14446, 15214, 15526, 16294]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen053.prices[5]) (cert_member ScalarArchive.ScalarFifteen053.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen053.prices[6]) (cert_member ScalarArchive.ScalarFifteen053.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen053.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen054.prices[0]) (cert_member ScalarArchive.ScalarFifteen054.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen039.prices[7]) (cert_member ScalarArchive.ScalarFifteen039.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen039.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen040.prices[3]) (cert_member ScalarArchive.ScalarFifteen040.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen040.prices[5]) (cert_member ScalarArchive.ScalarFifteen040.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen040.prices[7]) (cert_member ScalarArchive.ScalarFifteen040.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen040.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen041.prices[1]) (cert_member ScalarArchive.ScalarFifteen041.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen041.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_16 (b:ℕ) (mem:b∈[16494, 17262, 17574, 18342, 22622, 23390, 23702, 24470]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen041.prices[3]) (cert_member ScalarArchive.ScalarFifteen041.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen041.prices[4]) (cert_member ScalarArchive.ScalarFifteen041.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen041.prices[6]) (cert_member ScalarArchive.ScalarFifteen041.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen041.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen042.prices[0]) (cert_member ScalarArchive.ScalarFifteen042.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen042.prices[4]) (cert_member ScalarArchive.ScalarFifteen042.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen042.prices[6]) (cert_member ScalarArchive.ScalarFifteen042.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen042.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen043.prices[0]) (cert_member ScalarArchive.ScalarFifteen043.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen043.prices[2]) (cert_member ScalarArchive.ScalarFifteen043.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen043.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_24 (b:ℕ) (mem:b∈[24624, 25392, 25848, 26616, 30720, 31488, 31944, 32712]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen043.prices[4]) (cert_member ScalarArchive.ScalarFifteen043.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen043.prices[6]) (cert_member ScalarArchive.ScalarFifteen043.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen043.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen044.prices[0]) (cert_member ScalarArchive.ScalarFifteen044.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen044.prices[1]) (cert_member ScalarArchive.ScalarFifteen044.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen044.prices[2]) (cert_member ScalarArchive.ScalarFifteen044.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen044.prices[4]) (cert_member ScalarArchive.ScalarFifteen044.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen044.prices[5]) (cert_member ScalarArchive.ScalarFifteen044.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen044.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen044.prices[7]) (cert_member ScalarArchive.ScalarFifteen044.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen044.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_32 (b:ℕ) (mem:b∈[33228, 33484, 34052, 34308, 39420, 39676, 40244, 40500]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen045.prices[1]) (cert_member ScalarArchive.ScalarFifteen045.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen045.prices[3]) (cert_member ScalarArchive.ScalarFifteen045.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen045.prices[5]) (cert_member ScalarArchive.ScalarFifteen045.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen045.prices[7]) (cert_member ScalarArchive.ScalarFifteen045.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen045.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen046.prices[1]) (cert_member ScalarArchive.ScalarFifteen046.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen046.prices[3]) (cert_member ScalarArchive.ScalarFifteen046.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen046.prices[4]) (cert_member ScalarArchive.ScalarFifteen046.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen046.prices[5]) (cert_member ScalarArchive.ScalarFifteen046.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen046.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_40 (b:ℕ) (mem:b∈[41362, 41618, 42330, 42586, 47522, 47778, 48490, 48746]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen046.prices[7]) (cert_member ScalarArchive.ScalarFifteen046.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen046.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen047.prices[1]) (cert_member ScalarArchive.ScalarFifteen047.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen047.prices[3]) (cert_member ScalarArchive.ScalarFifteen047.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen047.prices[5]) (cert_member ScalarArchive.ScalarFifteen047.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen047.prices[7]) (cert_member ScalarArchive.ScalarFifteen047.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen047.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen048.prices[1]) (cert_member ScalarArchive.ScalarFifteen048.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen048.prices[3]) (cert_member ScalarArchive.ScalarFifteen048.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen048.prices[5]) (cert_member ScalarArchive.ScalarFifteen048.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen048.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_48 (b:ℕ) (mem:b∈[49570, 49826, 50538, 50794, 55698, 55954, 56666, 56922]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen048.prices[7]) (cert_member ScalarArchive.ScalarFifteen048.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen048.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen049.prices[1]) (cert_member ScalarArchive.ScalarFifteen049.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen049.prices[3]) (cert_member ScalarArchive.ScalarFifteen049.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen049.prices[5]) (cert_member ScalarArchive.ScalarFifteen049.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen049.prices[7]) (cert_member ScalarArchive.ScalarFifteen049.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen049.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen050.prices[1]) (cert_member ScalarArchive.ScalarFifteen050.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen050.prices[3]) (cert_member ScalarArchive.ScalarFifteen050.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen050.prices[5]) (cert_member ScalarArchive.ScalarFifteen050.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen050.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_56 (b:ℕ) (mem:b∈[57852, 58108, 58676, 58932, 63948, 64204, 64772, 65028]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen050.prices[7]) (cert_member ScalarArchive.ScalarFifteen050.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen050.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen051.prices[1]) (cert_member ScalarArchive.ScalarFifteen051.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen051.prices[3]) (cert_member ScalarArchive.ScalarFifteen051.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen051.prices[5]) (cert_member ScalarArchive.ScalarFifteen051.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen051.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen052.prices[0]) (cert_member ScalarArchive.ScalarFifteen052.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen052.prices[1]) (cert_member ScalarArchive.ScalarFifteen052.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen052.prices[3]) (cert_member ScalarArchive.ScalarFifteen052.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen052.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen052.prices[5]) (cert_member ScalarArchive.ScalarFifteen052.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen052.checked) (by decide +kernel) (by decide +kernel)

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

end Binary57.LocalPrices.FamilyFifteen02
