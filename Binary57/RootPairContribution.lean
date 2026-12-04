import Binary57.SingularProduct
import Binary57.SixSectionUnits
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem root_pairs_le (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (z:Word 6) (nz:z≠0) (u:Word 2) (j:Fin 57) (on:(D.word z u).val j≠0) :
    (∑ r∈Finset.univ.erase (0:Word 2),D.ht 0 r*D.ht z (u+r))≤
      products (D.word z u) j := by
  let c:=D.word z u
  let S:=Finset.univ.erase (0:Word 2)
  let choose (r:Word 2):C:=if (D.word 0 r).val j=0 then D.word 0 r else D.word z (u+r)
  let val (x:C):ℤ:=height x.val*height (x+c).val
  have law (r:Word 2):D.word z (u+r)=c+D.word 0 r:=by
    change D.coords (z,u+r)=D.coords (z,u)+D.coords (0,r)
    rw [←map_add]
    congr 1
    exact Prod.ext (add_zero _).symm rfl
  have pair (r:Word 2):D.word z (u+r)+c=D.word 0 r:=by
    rw [law,add_comm c (D.word 0 r),add_assoc,twice_codeword,add_zero]
  have nz1 (r:Word 2):D.word z (u+r)≠0:=fun a=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp a))
  have r0 (r:Word 2) (nr:r≠0):D.word 0 r≠0:=fun a=>nr (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp a))
  have ev1:c.val j=1:=(Binary60.Low.bitCases _).resolve_left on
  have chosen : Finset.image choose S ⊆ (Binary58.half C j).erase 0 := by
    intro x mx
    obtain ⟨r,mr,rfl⟩:=Finset.mem_image.mp mx
    have nr: r≠0:=(Finset.mem_erase.mp mr).1
    apply Finset.mem_erase.mpr
    by_cases t:(D.word 0 r).val j=0
    · rw [show choose r=D.word 0 r from if_pos t]
      exact ⟨r0 r nr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩
    · rw [show choose r=D.word z (u+r) from if_neg t]
      refine ⟨nz1 r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      have v:(D.word 0 r).val j=1:=(Binary60.Low.bitCases _).resolve_left t
      rw [law,Submodule.coe_add,Pi.add_apply,ev1,v]
      exact (by decide : (1:F)+1=0)
  have inj:Function.Injective choose:=by
    intro a b e
    unfold choose at e
    split_ifs at e <;> rename_i ra rb
    · exact congrArg Prod.snd (D.coords.injective e)
    · exact (nz (congrArg Prod.fst (D.coords.injective e)).symm).elim
    · exact (nz (congrArg Prod.fst (D.coords.injective e))).elim
    · exact add_left_cancel (congrArg Prod.snd (D.coords.injective e))
  have cost (r:Word 2):val (choose r)=D.ht 0 r*D.ht z (u+r):=by
    unfold choose val
    split
    · rw [add_comm (D.word 0 r) c,←law]
      rfl
    · rw [pair,mul_comm]
      rfl
  have non (x:C) (m:x∈(Binary58.half C j).erase 0) (h:x∉Finset.image choose S):0≤val x:=by
    have n := pair_nonneg hd c x j on m
    have xe:=ev x
    have ye:=ev (x+c)
    have a:=t_split xe
    have b:=t_split ye
    unfold bitOdd at a b
    have hh:0≤height x.val:=by omega
    have jj:0≤height (x+c).val:=by omega
    exact mul_nonneg hh jj
  have bound:=Finset.sum_le_sum_of_subset_of_nonneg (f:=val) chosen non
  rw [Finset.sum_image inj.injOn] at bound
  simp only [cost] at bound
  exact bound
end Binary57.Chart
