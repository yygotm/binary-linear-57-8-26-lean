import Binary57.SingularProduct
import Binary57.SixSectionUnits
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

 

theorem products_of_separated {C:BinaryCode 57} (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (c:C) (j:Fin 57) (on:c.val j≠0)
    {I:Type} (S:Finset I) (L:I→C) (inj:Function.Injective L)
    (n0:∀ a∈S,L a≠0) (nc:∀ a∈S,L a≠c)
    (sep:∀ a∈S,∀ b∈S,L a+c≠L b) :
    (∑ a∈S,height (L a).val*height (L a+c).val)≤products c j := by
  let choose (a:I):C:=if (L a).val j=0 then L a else L a+c
  let val (x:C):ℤ:=height x.val*height (x+c).val
  have cc (x:C):(x+c)+c=x:=by rw [add_assoc,twice_codeword,add_zero]
  have en:c.val j=1:=(Binary60.Low.bitCases _).resolve_left on
  have inc:Finset.image choose S⊆(Binary58.half C j).erase 0:=by
    intro y my
    obtain ⟨a,ma,rfl⟩:=Finset.mem_image.mp my
    apply Finset.mem_erase.mpr
    by_cases eq:(L a).val j=0
    · rw [show choose a=L a from if_pos eq]
      exact ⟨n0 a ma,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩
    · rw [show choose a=L a+c from if_neg eq]
      have nn:L a+c≠0:=fun k=>nc a ma (Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val k)))
      refine ⟨nn,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      rw [Submodule.coe_add,Pi.add_apply,en,(Binary60.Low.bitCases _).resolve_left eq]
      exact (by decide : (1:F)+1=0)
  have cinj:Set.InjOn choose (S:Set I):=by
    intro a ma b mb e
    unfold choose at e
    split_ifs at e
    · exact inj e
    · exact (sep b mb a ma e.symm).elim
    · exact (sep a ma b mb e).elim
    · exact inj (add_right_cancel e)
  have law (a:I):val (choose a)=val (L a):=by
    unfold choose
    split
    · rfl
    · unfold val
      rw [cc,mul_comm]
  have non (x:C) (m:x∈(Binary58.half C j).erase 0) (h:x∉Finset.image choose S):0≤val x:=by
    have t:=pair_nonneg hd c x j on m
    have a:=t_split (ev x)
    have b:=t_split (ev (x+c))
    unfold bitOdd at a b
    exact mul_nonneg (show 0≤height x.val by omega) (show 0≤height (x+c).val by omega)
  have sum:=Finset.sum_le_sum_of_subset_of_nonneg (f:=val) inc non
  rw [Finset.sum_image cinj] at sum
  simp only [law] at sum
  exact sum
end Binary57.Marks
