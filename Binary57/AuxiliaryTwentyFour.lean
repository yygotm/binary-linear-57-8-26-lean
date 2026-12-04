import Binary57.AuxiliaryDual
import Binary57.AuxRankFourWalsh
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem eval_aux_twenty_four (hr:Module.finrank F (radical C)=2) (g:Word 6→F) (dg:degreeLE 2 g) (mg:mass g=24) :
    ∃ (L:Submodule F (Word 6)) (Q:L→F),Module.finrank F L=4 ∧ Q 0=0 ∧ degreeLE 2 Q ∧
      (∑ x:L,sign (Q x))=4*sign (g 0) ∧
      (∀ p:L,p.val≠0→D.multEval (fun y=>((g y).val:ℤ)) p.val=16-8*(Q p).val) ∧
      (∀ p∉L,D.multEval (fun y=>((g y).val:ℤ)) p=12) := by
  obtain ⟨L,Q,dim,q0,dQ,hIn,hOut⟩:=D.rank_four_walsh_degree hr g dg mg
  have gain:(∑ x:L,sign (Q x))=4*sign (g 0):=by
    let a:=D.FT (fun y=>sign (g y))
    have inv:=D.plane_twice hr (fun y=>sign (g y)) 0
    change (∑ y,a y*D.pk 0 y)=64*sign (g 0) at inv
    simp only [pk,map_zero,LinearMap.zero_apply,show sign (0:F)=1 by decide,mul_one] at inv
    let S:Finset (Word 6):=Finset.univ.filter (fun y=>y∈L)
    have all:(∑ x:L,a x.val)=∑ y:Word 6,a y:=by
      have eq:(∑ x:L,a x.val)=∑ y∈S,a y:=(Finset.sum_subtype S (fun y=>by simp [S]) a).symm
      rw [eq]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ not
      exact hOut y (fun h=>not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    rw [←all] at inv
    simp only [show ∀ y:L,a y.val=16*sign (Q y) from hIn,←Finset.mul_sum] at inv
    omega
  refine ⟨L,Q,dim,q0,dQ,gain,fun x nx=>?_,fun x nx=>?_⟩
  · have b:=D.evaluation_from_walsh hr g x.val nx
    rw [mg,hIn] at b
    have t:sign (Q x)=1-2*((Q x).val:ℤ):=(by decide : ∀ a:F,sign a=1-2*(a.val:ℤ)) _
    rw [t] at b
    omega
  · have q:x≠0:=fun t=>nx (t ▸ L.zero_mem)
    have b:=D.evaluation_from_walsh hr g x q
    rw [mg,hOut x nx] at b
    omega

end Binary57.Chart
