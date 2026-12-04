import Binary57.ColorCounting
import Binary57.TranspositionFrame
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C:BinaryCode 57}
theorem nine_good_frame (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0) (sz:(goods C).card=9):Nonempty (StarFrame C):=by
  let S:=goods C
  have make (p:MonoSet S 1 4):Nonempty (StarFrame C):=by
    obtain ⟨T,sub,n,p⟩:=p
    let e:Fin 4 ↪ T := (Fin.castLEEmb (show 4≤Fintype.card T by simpa using n)).trans (Fintype.equivFin T).symm.toEmbedding
    refine ⟨⟨fun i=>(e i).val,fun i=>sub (e i).property,fun i j=>?_⟩⟩
    split_ifs with eq
    · subst j; exact Symplectic.alternating ev _
    · exact p _ (e i).property _ (e j).property (fun h=>eq (e.injective (Subtype.ext h)))
  by_contra no
  have nine:S.card=9:=sz
  have cubic (x:C) (mx:x∈S):(neighbors S x).card=3:=by
    let N:=neighbors S x
    have ns (y:C) (m:y∈N):y∈S ∧ y≠x ∧ dot x.val y.val=0:=Finset.mem_filter.mp m
    have upper:N.card≤3:=by
      by_contra! big
      apply no; apply make
      refine ⟨N,fun y my=>(ns y my).1,by omega,?_⟩
      intro y my z mz ne
      apply (Binary60.Low.bitCases _).resolve_left; intro bad
      exact triangle_contra hk hd ev hi hr x y z (in_goods mx) (in_goods (ns _ my).1) (in_goods (ns _ mz).1)
        (ns _ my).2.1.symm (ns _ mz).2.1.symm ne (ns _ my).2.2 (ns _ mz).2.2 bad
    change N.card=3
    by_contra ne
    let O:=S.erase x \ N
    have sub:N⊆S.erase x:=fun y my=>Finset.mem_erase.mpr ⟨(ns _ my).2.1,(ns _ my).1⟩
    have l:O.card=(S.erase x).card-N.card:=Finset.card_sdiff_of_subset sub
    have first:=Finset.card_erase_add_one mx
    have side (y:C) (my:y∈O):y∈S ∧ y≠x ∧ dot x.val y.val=1:=by
      obtain ⟨me,out⟩:=Finset.mem_sdiff.mp my; obtain ⟨yx,ms⟩:=Finset.mem_erase.mp me
      exact ⟨ms,yx,(Binary60.Low.bitCases _).resolve_left (fun p=>out (Finset.mem_filter.mpr ⟨ms,yx,p⟩))⟩
    rcases six_mono O (by omega) with ⟨T,t,k,h⟩|p
    · have cap:=orthogonal_group_cap hk hd ev hi hr T (fun z m=>in_goods (side z (t m)).1) (by
        intro a ma b mb; by_cases e:a=b
        · subst b; exact Symplectic.alternating ev a
        · exact h a ma b mb e)
      omega
    · exact no (make (add_one_nonorth mx side p))
  let G:SimpleGraph S:= {
    Adj := fun x y => y.val≠x.val ∧ dot x.val.val y.val.val=0
    symm := ⟨fun x y h=>⟨Ne.symm h.1,(dot_comm _ _).trans h.2⟩⟩
    loopless := ⟨fun x h=>h.1 rfl⟩ }
  have eq (x:S):G.degree x=3:=by
    have img:(G.neighborFinset x).image Subtype.val=neighbors S x.val:=by
      ext z; constructor
      · intro m; obtain ⟨y,my,rfl⟩:=Finset.mem_image.mp m
        exact Finset.mem_filter.mpr ⟨y.property,(G.mem_neighborFinset _ _).mp my⟩
      · intro m; obtain ⟨ms,rel⟩:=Finset.mem_filter.mp m
        exact Finset.mem_image.mpr ⟨⟨z,ms⟩,(G.mem_neighborFinset _ _).mpr rel,rfl⟩
    have card:=congrArg Finset.card img
    rw [Finset.card_image_of_injective _ Subtype.val_injective,G.card_neighborFinset_eq_degree,cubic _ x.property] at card
    exact card
  have parity:=G.sum_degrees_eq_twice_card_edges
  have pop : (∑ a:S,G.degree a)=27:=by simp [eq,nine]
  rw [pop] at parity
  omega
end Binary57.Marks
