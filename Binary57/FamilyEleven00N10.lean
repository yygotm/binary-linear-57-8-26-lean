import Binary57.FamilyEleven00Index
import Binary57.ScalarEleven007
import Binary57.ScalarEleven008
import Binary57.ScalarEleven009
import Binary57.ScalarEleven010
import Binary57.ScalarEleven011
import Binary57.ScalarEleven012
import Binary57.ScalarEleven013
import Binary57.ScalarEleven014
import Binary57.ScalarEleven015
import Binary57.ScalarEleven016
import Binary57.ScalarEleven017
import Binary57.ScalarEleven018
import Binary57.ScalarEleven019
import Binary57.ScalarEleven020
namespace Binary57.LocalPrices.FamilyEleven00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors10 : List (ℕ × ℤ) := [(1992,18), (6960,18), (7416,18), (8286,20), (9054,20), (14446,18), (15214,22), (15526,10), (16294,18), (16494,20), (17262,20), (22622,18), (23390,22), (23702,10), (24470,18), (25848,18), (26616,28), (30720,18), (32712,18), (33228,18), (33484,18), (34052,18), (34308,18), (39420,20), (39676,20), (40244,20), (40500,20), (42330,20), (42586,18), (47522,18), (48746,16), (50538,18), (50794,20), (55954,18), (56666,16), (57852,18), (58108,18), (58676,18), (58932,18)]
def lower10 (b:ℕ):ℤ:=((survivors10.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive10 : ∀ b∈data.masks,lower10 b≤data.budget 10→b∈survivors10.map Prod.fst :=
  by decide +kernel

private theorem classify10_0 (b:ℕ) (mem:b∈[0, 768, 1224, 1992, 6192, 6960, 7416, 8184]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven007.prices[7]) (cert_member ScalarArchive.ScalarEleven007.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven007.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven019.prices[7]) (cert_member ScalarArchive.ScalarEleven019.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven008.prices[1]) (cert_member ScalarArchive.ScalarEleven008.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven010.prices[1]) (cert_member ScalarArchive.ScalarEleven010.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven018.prices[6]) (cert_member ScalarArchive.ScalarEleven018.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven019.prices[4]) (cert_member ScalarArchive.ScalarEleven019.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven019.prices[6]) (cert_member ScalarArchive.ScalarEleven019.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven020.prices[0]) (cert_member ScalarArchive.ScalarEleven020.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven020.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_8 (b:ℕ) (mem:b∈[8286, 9054, 9366, 10134, 14446, 15214, 15526, 16294]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven020.prices[2]) (cert_member ScalarArchive.ScalarEleven020.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven020.prices[4]) (cert_member ScalarArchive.ScalarEleven020.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven020.prices[5]) (cert_member ScalarArchive.ScalarEleven020.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven008.prices[0]) (cert_member ScalarArchive.ScalarEleven008.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven008.prices[3]) (cert_member ScalarArchive.ScalarEleven008.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven008.prices[5]) (cert_member ScalarArchive.ScalarEleven008.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven008.prices[7]) (cert_member ScalarArchive.ScalarEleven008.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven008.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven009.prices[1]) (cert_member ScalarArchive.ScalarEleven009.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven009.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_16 (b:ℕ) (mem:b∈[16494, 17262, 17574, 18342, 22622, 23390, 23702, 24470]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven009.prices[3]) (cert_member ScalarArchive.ScalarEleven009.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven009.prices[5]) (cert_member ScalarArchive.ScalarEleven009.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven009.prices[6]) (cert_member ScalarArchive.ScalarEleven009.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven009.prices[7]) (cert_member ScalarArchive.ScalarEleven009.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven009.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven010.prices[3]) (cert_member ScalarArchive.ScalarEleven010.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven010.prices[5]) (cert_member ScalarArchive.ScalarEleven010.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven010.prices[7]) (cert_member ScalarArchive.ScalarEleven010.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven011.prices[1]) (cert_member ScalarArchive.ScalarEleven011.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven011.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_24 (b:ℕ) (mem:b∈[24624, 25392, 25848, 26616, 30720, 31488, 31944, 32712]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven011.prices[2]) (cert_member ScalarArchive.ScalarEleven011.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven011.prices[3]) (cert_member ScalarArchive.ScalarEleven011.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven011.prices[5]) (cert_member ScalarArchive.ScalarEleven011.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven011.prices[7]) (cert_member ScalarArchive.ScalarEleven011.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven012.prices[1]) (cert_member ScalarArchive.ScalarEleven012.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven012.prices[2]) (cert_member ScalarArchive.ScalarEleven012.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven012.prices[3]) (cert_member ScalarArchive.ScalarEleven012.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven012.prices[5]) (cert_member ScalarArchive.ScalarEleven012.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven012.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_32 (b:ℕ) (mem:b∈[33228, 33484, 34052, 34308, 39420, 39676, 40244, 40500]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven012.prices[7]) (cert_member ScalarArchive.ScalarEleven012.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven013.prices[1]) (cert_member ScalarArchive.ScalarEleven013.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven013.prices[3]) (cert_member ScalarArchive.ScalarEleven013.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven013.prices[5]) (cert_member ScalarArchive.ScalarEleven013.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven013.prices[7]) (cert_member ScalarArchive.ScalarEleven013.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven014.prices[1]) (cert_member ScalarArchive.ScalarEleven014.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven014.prices[3]) (cert_member ScalarArchive.ScalarEleven014.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven014.prices[5]) (cert_member ScalarArchive.ScalarEleven014.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven014.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_40 (b:ℕ) (mem:b∈[41362, 41618, 42330, 42586, 47522, 47778, 48490, 48746]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven014.prices[6]) (cert_member ScalarArchive.ScalarEleven014.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven014.prices[7]) (cert_member ScalarArchive.ScalarEleven014.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven015.prices[1]) (cert_member ScalarArchive.ScalarEleven015.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven015.prices[3]) (cert_member ScalarArchive.ScalarEleven015.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven015.prices[5]) (cert_member ScalarArchive.ScalarEleven015.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven015.prices[6]) (cert_member ScalarArchive.ScalarEleven015.prices ⟨6,by decide⟩ ScalarArchive.ScalarEleven015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven015.prices[7]) (cert_member ScalarArchive.ScalarEleven015.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven016.prices[1]) (cert_member ScalarArchive.ScalarEleven016.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven016.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_48 (b:ℕ) (mem:b∈[49570, 49826, 50538, 50794, 55698, 55954, 56666, 56922]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven016.prices[2]) (cert_member ScalarArchive.ScalarEleven016.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven016.prices[3]) (cert_member ScalarArchive.ScalarEleven016.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven016.prices[5]) (cert_member ScalarArchive.ScalarEleven016.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven016.prices[7]) (cert_member ScalarArchive.ScalarEleven016.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven017.prices[0]) (cert_member ScalarArchive.ScalarEleven017.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven017.prices[2]) (cert_member ScalarArchive.ScalarEleven017.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven017.prices[4]) (cert_member ScalarArchive.ScalarEleven017.prices ⟨4,by decide⟩ ScalarArchive.ScalarEleven017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven017.prices[5]) (cert_member ScalarArchive.ScalarEleven017.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven017.checked) (by decide +kernel) (by decide +kernel)

private theorem classify10_56 (b:ℕ) (mem:b∈[57852, 58108, 58676, 58932, 63948, 64204, 64772, 65028]) :
    ScalarClaim index 10 b (lower10 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven017.prices[7]) (cert_member ScalarArchive.ScalarEleven017.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven018.prices[1]) (cert_member ScalarArchive.ScalarEleven018.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven018.prices[3]) (cert_member ScalarArchive.ScalarEleven018.prices ⟨3,by decide⟩ ScalarArchive.ScalarEleven018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarEleven018.prices[5]) (cert_member ScalarArchive.ScalarEleven018.prices ⟨5,by decide⟩ ScalarArchive.ScalarEleven018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven018.prices[7]) (cert_member ScalarArchive.ScalarEleven018.prices ⟨7,by decide⟩ ScalarArchive.ScalarEleven018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven019.prices[0]) (cert_member ScalarArchive.ScalarEleven019.prices ⟨0,by decide⟩ ScalarArchive.ScalarEleven019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven019.prices[1]) (cert_member ScalarArchive.ScalarEleven019.prices ⟨1,by decide⟩ ScalarArchive.ScalarEleven019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarEleven019.prices[2]) (cert_member ScalarArchive.ScalarEleven019.prices ⟨2,by decide⟩ ScalarArchive.ScalarEleven019.checked) (by decide +kernel) (by decide +kernel)

theorem classify10 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 10 b (lower10 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 768, 1224, 1992, 6192, 6960, 7416, 8184] ∨ b∈[8286, 9054, 9366, 10134, 14446, 15214, 15526, 16294] ∨ b∈[16494, 17262, 17574, 18342, 22622, 23390, 23702, 24470] ∨ b∈[24624, 25392, 25848, 26616, 30720, 31488, 31944, 32712] ∨ b∈[33228, 33484, 34052, 34308, 39420, 39676, 40244, 40500] ∨ b∈[41362, 41618, 42330, 42586, 47522, 47778, 48490, 48746] ∨ b∈[49570, 49826, 50538, 50794, 55698, 55954, 56666, 56922] ∨ b∈[57852, 58108, 58676, 58932, 63948, 64204, 64772, 65028] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify10_0 b e
  · exact classify10_8 b e
  · exact classify10_16 b e
  · exact classify10_24 b e
  · exact classify10_32 b e
  · exact classify10_40 b e
  · exact classify10_48 b e
  · exact classify10_56 b e

end Binary57.LocalPrices.FamilyEleven00
