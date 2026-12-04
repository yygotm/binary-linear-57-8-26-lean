import Binary57.FamilyFifteen03Index
import Binary57.ScalarFifteen054
import Binary57.ScalarFifteen055
import Binary57.ScalarFifteen056
import Binary57.ScalarFifteen057
import Binary57.ScalarFifteen058
import Binary57.ScalarFifteen059
import Binary57.ScalarFifteen060
import Binary57.ScalarFifteen061
import Binary57.ScalarFifteen062
import Binary57.ScalarFifteen063
import Binary57.ScalarFifteen064
import Binary57.ScalarFifteen065
import Binary57.ScalarFifteen066
import Binary57.ScalarFifteen067
import Binary57.ScalarFifteen068
namespace Binary57.LocalPrices.FamilyFifteen03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(547,22), (3140,14), (3687,16), (4517,16), (4998,16), (7649,16), (8130,22), (8256,12), (11815,18), (12773,16), (13254,18), (16745,14), (17226,14), (19757,16), (20238,18), (20684,20), (21231,22), (23688,14), (24235,14), (24873,16), (25354,22), (28013,10), (28494,14), (28812,14), (29359,14), (32491,18), (33009,10), (33490,14), (36021,16), (36502,18), (37751,22), (40208,14), (40755,14), (41137,16), (41618,22), (44277,14), (44758,14), (45332,14), (45879,14), (48464,20), (49011,18), (50107,22), (52700,16), (53309,12), (56441,16), (56922,22), (58363,16), (61375,18), (61565,16), (62046,18), (64569,16), (65050,16)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 547, 3140, 3687, 4517, 4998, 7649, 8130]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen054.prices[1]) (cert_member ScalarArchive.ScalarFifteen054.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen065.prices[3]) (cert_member ScalarArchive.ScalarFifteen065.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen059.prices[0]) (cert_member ScalarArchive.ScalarFifteen059.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen060.prices[5]) (cert_member ScalarArchive.ScalarFifteen060.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen062.prices[6]) (cert_member ScalarArchive.ScalarFifteen062.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen064.prices[1]) (cert_member ScalarArchive.ScalarFifteen064.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen067.prices[7]) (cert_member ScalarArchive.ScalarFifteen067.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen068.prices[1]) (cert_member ScalarArchive.ScalarFifteen068.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen068.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[8256, 8803, 11268, 11815, 12773, 13254, 15777, 16258]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen068.prices[3]) (cert_member ScalarArchive.ScalarFifteen068.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen068.prices[4]) (cert_member ScalarArchive.ScalarFifteen068.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen068.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen054.prices[2]) (cert_member ScalarArchive.ScalarFifteen054.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen054.prices[4]) (cert_member ScalarArchive.ScalarFifteen054.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen054.prices[6]) (cert_member ScalarArchive.ScalarFifteen054.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen054.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen055.prices[0]) (cert_member ScalarArchive.ScalarFifteen055.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen055.prices[1]) (cert_member ScalarArchive.ScalarFifteen055.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen055.prices[2]) (cert_member ScalarArchive.ScalarFifteen055.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen055.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_16 (b:ℕ) (mem:b∈[16745, 17226, 19757, 20238, 20684, 21231, 23688, 24235]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen055.prices[4]) (cert_member ScalarArchive.ScalarFifteen055.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen055.prices[6]) (cert_member ScalarArchive.ScalarFifteen055.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen055.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen056.prices[0]) (cert_member ScalarArchive.ScalarFifteen056.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen056.prices[2]) (cert_member ScalarArchive.ScalarFifteen056.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen056.prices[4]) (cert_member ScalarArchive.ScalarFifteen056.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen056.prices[6]) (cert_member ScalarArchive.ScalarFifteen056.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen056.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen057.prices[0]) (cert_member ScalarArchive.ScalarFifteen057.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen057.prices[2]) (cert_member ScalarArchive.ScalarFifteen057.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen057.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_24 (b:ℕ) (mem:b∈[24873, 25354, 28013, 28494, 28812, 29359, 31944, 32491]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen057.prices[4]) (cert_member ScalarArchive.ScalarFifteen057.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen057.prices[6]) (cert_member ScalarArchive.ScalarFifteen057.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen057.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen058.prices[0]) (cert_member ScalarArchive.ScalarFifteen058.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen058.prices[2]) (cert_member ScalarArchive.ScalarFifteen058.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen058.prices[4]) (cert_member ScalarArchive.ScalarFifteen058.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen058.prices[6]) (cert_member ScalarArchive.ScalarFifteen058.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen058.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen059.prices[1]) (cert_member ScalarArchive.ScalarFifteen059.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen059.prices[3]) (cert_member ScalarArchive.ScalarFifteen059.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen059.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_32 (b:ℕ) (mem:b∈[33009, 33490, 36021, 36502, 37204, 37751, 40208, 40755]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen059.prices[5]) (cert_member ScalarArchive.ScalarFifteen059.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen059.prices[7]) (cert_member ScalarArchive.ScalarFifteen059.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen059.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen060.prices[1]) (cert_member ScalarArchive.ScalarFifteen060.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen060.prices[3]) (cert_member ScalarArchive.ScalarFifteen060.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen060.prices[6]) (cert_member ScalarArchive.ScalarFifteen060.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen060.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen061.prices[0]) (cert_member ScalarArchive.ScalarFifteen061.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen061.prices[2]) (cert_member ScalarArchive.ScalarFifteen061.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen061.prices[4]) (cert_member ScalarArchive.ScalarFifteen061.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen061.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_40 (b:ℕ) (mem:b∈[41137, 41618, 44277, 44758, 45332, 45879, 48464, 49011]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen061.prices[6]) (cert_member ScalarArchive.ScalarFifteen061.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen061.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen062.prices[0]) (cert_member ScalarArchive.ScalarFifteen062.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen062.prices[2]) (cert_member ScalarArchive.ScalarFifteen062.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen062.prices[4]) (cert_member ScalarArchive.ScalarFifteen062.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen062.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen063.prices[0]) (cert_member ScalarArchive.ScalarFifteen063.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen063.prices[2]) (cert_member ScalarArchive.ScalarFifteen063.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen063.prices[4]) (cert_member ScalarArchive.ScalarFifteen063.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen063.prices[6]) (cert_member ScalarArchive.ScalarFifteen063.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen063.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_48 (b:ℕ) (mem:b∈[49560, 50107, 52700, 53247, 53309, 53790, 56441, 56922]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen063.prices[7]) (cert_member ScalarArchive.ScalarFifteen063.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen063.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen064.prices[3]) (cert_member ScalarArchive.ScalarFifteen064.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen064.prices[5]) (cert_member ScalarArchive.ScalarFifteen064.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen064.prices[6]) (cert_member ScalarArchive.ScalarFifteen064.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen064.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen065.prices[0]) (cert_member ScalarArchive.ScalarFifteen065.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen065.prices[1]) (cert_member ScalarArchive.ScalarFifteen065.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen065.prices[5]) (cert_member ScalarArchive.ScalarFifteen065.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen065.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen065.prices[7]) (cert_member ScalarArchive.ScalarFifteen065.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen065.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_56 (b:ℕ) (mem:b∈[57816, 58363, 60828, 61375, 61565, 62046, 64569, 65050]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen066.prices[0]) (cert_member ScalarArchive.ScalarFifteen066.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen066.prices[2]) (cert_member ScalarArchive.ScalarFifteen066.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen066.prices[3]) (cert_member ScalarArchive.ScalarFifteen066.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen066.prices[5]) (cert_member ScalarArchive.ScalarFifteen066.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen066.prices[7]) (cert_member ScalarArchive.ScalarFifteen066.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen066.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen067.prices[1]) (cert_member ScalarArchive.ScalarFifteen067.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen067.prices[3]) (cert_member ScalarArchive.ScalarFifteen067.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen067.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen067.prices[5]) (cert_member ScalarArchive.ScalarFifteen067.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen067.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 547, 3140, 3687, 4517, 4998, 7649, 8130] ∨ b∈[8256, 8803, 11268, 11815, 12773, 13254, 15777, 16258] ∨ b∈[16745, 17226, 19757, 20238, 20684, 21231, 23688, 24235] ∨ b∈[24873, 25354, 28013, 28494, 28812, 29359, 31944, 32491] ∨ b∈[33009, 33490, 36021, 36502, 37204, 37751, 40208, 40755] ∨ b∈[41137, 41618, 44277, 44758, 45332, 45879, 48464, 49011] ∨ b∈[49560, 50107, 52700, 53247, 53309, 53790, 56441, 56922] ∨ b∈[57816, 58363, 60828, 61375, 61565, 62046, 64569, 65050] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify14_0 b e
  · exact classify14_8 b e
  · exact classify14_16 b e
  · exact classify14_24 b e
  · exact classify14_32 b e
  · exact classify14_40 b e
  · exact classify14_48 b e
  · exact classify14_56 b e

end Binary57.LocalPrices.FamilyFifteen03
