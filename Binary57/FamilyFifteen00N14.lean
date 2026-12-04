import Binary57.FamilyFifteen00Index
import Binary57.ScalarFifteen010
import Binary57.ScalarFifteen011
import Binary57.ScalarFifteen012
import Binary57.ScalarFifteen013
import Binary57.ScalarFifteen014
import Binary57.ScalarFifteen015
import Binary57.ScalarFifteen016
import Binary57.ScalarFifteen017
import Binary57.ScalarFifteen018
import Binary57.ScalarFifteen019
import Binary57.ScalarFifteen020
import Binary57.ScalarFifteen021
import Binary57.ScalarFifteen022
import Binary57.ScalarFifteen023
import Binary57.ScalarFifteen024
import Binary57.ScalarFifteen025
namespace Binary57.LocalPrices.FamilyFifteen00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(192,18), (960,20), (2069,14), (2261,14), (2837,14), (3029,16), (4133,14), (4325,14), (4901,14), (5093,16), (6192,16), (6384,18), (6960,22), (7152,18), (8217,14), (8409,14), (8985,14), (9177,16), (10252,16), (10444,22), (11020,18), (11212,18), (12348,8), (12540,16), (13116,16), (13308,16), (14377,12), (14569,14), (15145,14), (16425,14), (16617,14), (17193,14), (17385,16), (18492,8), (18684,16), (19260,16), (19452,16), (20492,16), (20684,22), (21260,18), (21452,18), (22553,12), (22745,14), (23321,14), (24624,16), (24816,18), (25392,22), (25584,18), (26661,12), (26853,14), (27429,14), (28693,12), (28885,14), (29461,14), (30720,16), (31488,18)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 192, 768, 960, 2069, 2261, 2837, 3029]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen010.prices[1]) (cert_member ScalarArchive.ScalarFifteen010.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen014.prices[6]) (cert_member ScalarArchive.ScalarFifteen014.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen023.prices[6]) (cert_member ScalarArchive.ScalarFifteen023.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen025.prices[0]) (cert_member ScalarArchive.ScalarFifteen025.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen025.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen016.prices[0]) (cert_member ScalarArchive.ScalarFifteen016.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen017.prices[0]) (cert_member ScalarArchive.ScalarFifteen017.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen019.prices[6]) (cert_member ScalarArchive.ScalarFifteen019.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen020.prices[7]) (cert_member ScalarArchive.ScalarFifteen020.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen020.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[4133, 4325, 4901, 5093, 6192, 6384, 6960, 7152]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen021.prices[7]) (cert_member ScalarArchive.ScalarFifteen021.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen022.prices[1]) (cert_member ScalarArchive.ScalarFifteen022.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen022.prices[3]) (cert_member ScalarArchive.ScalarFifteen022.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen022.prices[5]) (cert_member ScalarArchive.ScalarFifteen022.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen022.prices[7]) (cert_member ScalarArchive.ScalarFifteen022.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen022.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen023.prices[1]) (cert_member ScalarArchive.ScalarFifteen023.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen023.prices[3]) (cert_member ScalarArchive.ScalarFifteen023.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen023.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen023.prices[5]) (cert_member ScalarArchive.ScalarFifteen023.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen023.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_16 (b:ℕ) (mem:b∈[8217, 8409, 8985, 9177, 10252, 10444, 11020, 11212]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen024.prices[0]) (cert_member ScalarArchive.ScalarFifteen024.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen024.prices[2]) (cert_member ScalarArchive.ScalarFifteen024.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen024.prices[4]) (cert_member ScalarArchive.ScalarFifteen024.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen024.prices[6]) (cert_member ScalarArchive.ScalarFifteen024.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen024.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen010.prices[3]) (cert_member ScalarArchive.ScalarFifteen010.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen010.prices[5]) (cert_member ScalarArchive.ScalarFifteen010.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen010.prices[7]) (cert_member ScalarArchive.ScalarFifteen010.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen010.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen011.prices[1]) (cert_member ScalarArchive.ScalarFifteen011.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen011.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_24 (b:ℕ) (mem:b∈[12348, 12540, 13116, 13308, 14377, 14569, 15145, 15337]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen011.prices[3]) (cert_member ScalarArchive.ScalarFifteen011.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen011.prices[5]) (cert_member ScalarArchive.ScalarFifteen011.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen011.prices[7]) (cert_member ScalarArchive.ScalarFifteen011.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen011.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen012.prices[1]) (cert_member ScalarArchive.ScalarFifteen012.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen012.prices[3]) (cert_member ScalarArchive.ScalarFifteen012.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen012.prices[5]) (cert_member ScalarArchive.ScalarFifteen012.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen012.prices[7]) (cert_member ScalarArchive.ScalarFifteen012.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen012.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen013.prices[0]) (cert_member ScalarArchive.ScalarFifteen013.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen013.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_32 (b:ℕ) (mem:b∈[16425, 16617, 17193, 17385, 18492, 18684, 19260, 19452]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen013.prices[2]) (cert_member ScalarArchive.ScalarFifteen013.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen013.prices[4]) (cert_member ScalarArchive.ScalarFifteen013.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen013.prices[6]) (cert_member ScalarArchive.ScalarFifteen013.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen013.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen014.prices[0]) (cert_member ScalarArchive.ScalarFifteen014.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen014.prices[2]) (cert_member ScalarArchive.ScalarFifteen014.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen014.prices[4]) (cert_member ScalarArchive.ScalarFifteen014.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen014.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen015.prices[0]) (cert_member ScalarArchive.ScalarFifteen015.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen015.prices[2]) (cert_member ScalarArchive.ScalarFifteen015.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen015.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_40 (b:ℕ) (mem:b∈[20492, 20684, 21260, 21452, 22553, 22745, 23321, 23513]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen015.prices[4]) (cert_member ScalarArchive.ScalarFifteen015.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen015.prices[6]) (cert_member ScalarArchive.ScalarFifteen015.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen015.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen016.prices[2]) (cert_member ScalarArchive.ScalarFifteen016.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen016.prices[4]) (cert_member ScalarArchive.ScalarFifteen016.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen016.prices[6]) (cert_member ScalarArchive.ScalarFifteen016.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen016.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen017.prices[2]) (cert_member ScalarArchive.ScalarFifteen017.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen017.prices[4]) (cert_member ScalarArchive.ScalarFifteen017.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen017.prices[5]) (cert_member ScalarArchive.ScalarFifteen017.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen017.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_48 (b:ℕ) (mem:b∈[24624, 24816, 25392, 25584, 26661, 26853, 27429, 27621]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen017.prices[7]) (cert_member ScalarArchive.ScalarFifteen017.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen017.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen018.prices[1]) (cert_member ScalarArchive.ScalarFifteen018.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen018.prices[3]) (cert_member ScalarArchive.ScalarFifteen018.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen018.prices[5]) (cert_member ScalarArchive.ScalarFifteen018.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen018.prices[7]) (cert_member ScalarArchive.ScalarFifteen018.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen018.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen019.prices[1]) (cert_member ScalarArchive.ScalarFifteen019.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen019.prices[3]) (cert_member ScalarArchive.ScalarFifteen019.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen019.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen019.prices[4]) (cert_member ScalarArchive.ScalarFifteen019.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen019.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_56 (b:ℕ) (mem:b∈[28693, 28885, 29461, 29653, 30720, 30912, 31488, 31680]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen020.prices[0]) (cert_member ScalarArchive.ScalarFifteen020.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen020.prices[2]) (cert_member ScalarArchive.ScalarFifteen020.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen020.prices[4]) (cert_member ScalarArchive.ScalarFifteen020.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen020.prices[5]) (cert_member ScalarArchive.ScalarFifteen020.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen020.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen021.prices[1]) (cert_member ScalarArchive.ScalarFifteen021.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen021.prices[2]) (cert_member ScalarArchive.ScalarFifteen021.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen021.prices[4]) (cert_member ScalarArchive.ScalarFifteen021.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen021.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen021.prices[5]) (cert_member ScalarArchive.ScalarFifteen021.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen021.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 192, 768, 960, 2069, 2261, 2837, 3029] ∨ b∈[4133, 4325, 4901, 5093, 6192, 6384, 6960, 7152] ∨ b∈[8217, 8409, 8985, 9177, 10252, 10444, 11020, 11212] ∨ b∈[12348, 12540, 13116, 13308, 14377, 14569, 15145, 15337] ∨ b∈[16425, 16617, 17193, 17385, 18492, 18684, 19260, 19452] ∨ b∈[20492, 20684, 21260, 21452, 22553, 22745, 23321, 23513] ∨ b∈[24624, 24816, 25392, 25584, 26661, 26853, 27429, 27621] ∨ b∈[28693, 28885, 29461, 29653, 30720, 30912, 31488, 31680] := by decide +kernel
  rcases cover b mem with e | e | e | e | e | e | e | e
  · exact classify14_0 b e
  · exact classify14_8 b e
  · exact classify14_16 b e
  · exact classify14_24 b e
  · exact classify14_32 b e
  · exact classify14_40 b e
  · exact classify14_48 b e
  · exact classify14_56 b e

end Binary57.LocalPrices.FamilyFifteen00
