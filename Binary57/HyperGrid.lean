import Binary57.HyperPairs
import Binary57.HyperLarge
namespace Binary57.Chart.PlaneMap
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic HyperPlanes
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} {D:Chart C 6 2} (A:PlaneMap D false)

theorem singular_neighbors (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (p:Fin 57) (sp:p∈singSites C) :
    ((singSites C).filter (fun i=>i≠p ∧ stdPair 3 0 (A.point p) (A.point i)=0)).card≤3 := by
  let N:=(singSites C).filter (fun i=>i≠p ∧ stdPair 3 0 (A.point p) (A.point i)=0)
  have prop (i:Fin 57) (m:i∈singSites C) : i∈selected C ∧ marked C i ∧ A.point i≠0 ∧ planeModel false (A.point i)=0 := by
    have a:=Finset.mem_filter.mp m
    have b:marked C i:=(Finset.mem_filter.mp a.1).2
    exact ⟨a.1,b,A.point_nonzero ev hf i b,(A.rep_value hk ev (by omega) i).symm.trans a.2⟩
  have P:=prop p sp
  let I:=pencil (A.point p)
  have nI : I.card=6:=size_six _ P.2.2.1 P.2.2.2
  have lower (j:Fin 57) (m:j∈N) : 2≤(I.filter (fun i=>i∈pencil (A.point j))).card := by
    obtain ⟨b,n,o⟩:=Finset.mem_filter.mp m
    have t:=prop j b
    have diff : A.point p≠A.point j := fun eq=>n (A.point_inj ev hi p j P.2.1 t.2.1 eq).symm
    have h:=common _ _ P.2.2.1 t.2.2.1 diff P.2.2.2 t.2.2.2 o
    have eq : I.filter (fun i=>i∈pencil (A.point j))=I∩pencil (A.point j) := by ext; simp
    rwa [eq]
  have upper (i:Fin 30) (m:i∈I) : (N.filter (fun j=>i∈pencil (A.point j))).card≤1 := by
    have contain : N.filter (fun j=>i∈pencil (A.point j))⊆(A.sites i).erase p := by
      intro j hj; obtain ⟨m,hit⟩:=Finset.mem_filter.mp hj; obtain ⟨s,n,_⟩:=Finset.mem_filter.mp m
      exact Finset.mem_erase.mpr ⟨n,Finset.mem_filter.mpr ⟨(prop j s).1,hit⟩⟩
    have card:=Finset.card_le_card contain
    have one:=Finset.card_erase_add_one (show p∈A.sites i from Finset.mem_filter.mpr ⟨P.1,m⟩)
    have total:=A.per_plane_cap hk hd ev branch i; omega
  have lo:=Finset.sum_le_sum (s:=N) lower
  have up:=Finset.sum_le_sum (s:=I) upper
  simp only [Finset.card_filter] at lo up
  rw [Finset.sum_comm] at lo
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,nI] at lo up
  change N.card≤3; omega
end Binary57.Chart.PlaneMap
