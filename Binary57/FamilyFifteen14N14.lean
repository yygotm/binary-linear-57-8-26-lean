import Binary57.FamilyFifteen14Index
import Binary57.ScalarFifteen098
import Binary57.ScalarFifteen099
import Binary57.ScalarFifteen100
import Binary57.ScalarFifteen101
namespace Binary57.LocalPrices.FamilyFifteen14
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def survivors14 : List (ℕ × ℤ) := [(0,20), (411,20), (16089,22), (16194,20), (16787,16), (37612,22), (37751,20), (44462,20), (53988,22), (54143,16), (60477,20)]
def lower14 (b:ℕ):ℤ:=((survivors14.find? (fun p=>p.1==b)).map Prod.snd).getD 1000
theorem survive14 : ∀ b∈data.masks,lower14 b≤data.budget 14→b∈survivors14.map Prod.fst :=
  by decide +kernel

private theorem classify14_0 (b:ℕ) (mem:b∈[0, 411, 16089, 16194, 16392, 16787, 32465, 32586]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen098.prices[6]) (cert_member ScalarArchive.ScalarFifteen098.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen098.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen100.prices[5]) (cert_member ScalarArchive.ScalarFifteen100.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen100.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen099.prices[0]) (cert_member ScalarArchive.ScalarFifteen099.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen099.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen099.prices[2]) (cert_member ScalarArchive.ScalarFifteen099.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen099.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen099.prices[3]) (cert_member ScalarArchive.ScalarFifteen099.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen099.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen099.prices[5]) (cert_member ScalarArchive.ScalarFifteen099.prices ⟨5,by decide⟩ ScalarArchive.ScalarFifteen099.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen099.prices[6]) (cert_member ScalarArchive.ScalarFifteen099.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen099.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen099.prices[7]) (cert_member ScalarArchive.ScalarFifteen099.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen099.checked) (by decide +kernel) (by decide +kernel)

private theorem classify14_8 (b:ℕ) (mem:b∈[37612, 37751, 44085, 44462, 53988, 54143, 60477, 60838]) :
    ScalarClaim index 14 b (lower14 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen100.prices[1]) (cert_member ScalarArchive.ScalarFifteen100.prices ⟨1,by decide⟩ ScalarArchive.ScalarFifteen100.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen100.prices[3]) (cert_member ScalarArchive.ScalarFifteen100.prices ⟨3,by decide⟩ ScalarArchive.ScalarFifteen100.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen100.prices[6]) (cert_member ScalarArchive.ScalarFifteen100.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen100.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen101.prices[0]) (cert_member ScalarArchive.ScalarFifteen101.prices ⟨0,by decide⟩ ScalarArchive.ScalarFifteen101.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen101.prices[2]) (cert_member ScalarArchive.ScalarFifteen101.prices ⟨2,by decide⟩ ScalarArchive.ScalarFifteen101.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen101.prices[4]) (cert_member ScalarArchive.ScalarFifteen101.prices ⟨4,by decide⟩ ScalarArchive.ScalarFifteen101.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.low (ScalarArchive.ScalarFifteen101.prices[6]) (cert_member ScalarArchive.ScalarFifteen101.prices ⟨6,by decide⟩ ScalarArchive.ScalarFifteen101.checked) (by decide +kernel) (by decide +kernel)
  · exact ScalarClaim.full (ScalarArchive.ScalarFifteen101.prices[7]) (cert_member ScalarArchive.ScalarFifteen101.prices ⟨7,by decide⟩ ScalarArchive.ScalarFifteen101.checked) (by decide +kernel) (by decide +kernel)

theorem classify14 (b:ℕ) (mem:b∈data.masks) :
    ScalarClaim index 14 b (lower14 b) := by
  have cover : ∀ b∈data.masks,b∈[0, 411, 16089, 16194, 16392, 16787, 32465, 32586] ∨ b∈[37612, 37751, 44085, 44462, 53988, 54143, 60477, 60838] := by decide +kernel
  rcases cover b mem with e | e
  · exact classify14_0 b e
  · exact classify14_8 b e

end Binary57.LocalPrices.FamilyFifteen14
