import Binary57.SixAuxNoSix
namespace Binary57.Chart.ExcessEvaluation
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

variable {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 6)

def checksOf (u:Word 6):Word 6→ₗ[F] F×F :=
  (Binary60.dotLin u).prod (Binary60.dotLin (u+1))

theorem check_eval (u x:Word 6):checksOf u x=(dot x u,dot x (u+1)):=rfl

theorem weight_complement (u:Word 6):wt u+wt (u+1)=6:=by
  unfold wt
  rw [norm_eq_sum,norm_eq_sum,←Finset.sum_add_distrib]
  have e (i:Fin 6):(u i).val+((u+1) i).val=1:=
    (by decide : ∀ b:F,b.val+(b+1).val=1) _
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin]
  rfl

theorem two_block_image (hr:Module.finrank F (radical C)=2)
    (rank:Module.finrank F T.eval.range=4) (ev:∀ x,2∣wt (T.eval x)):
    ∃ u:Word 6,wt u=3 ∧ T.eval.range=(checksOf u).ker := by
  obtain ⟨u,ort,lo,lc⟩:=T.codim_two_check hr (by omega) ev
  have h:=weight_complement u
  have wu:wt u=3:=by omega
  have uc:wt (u+1)=3:=by omega
  have on:∃ i,u i=1:=by
    by_contra! bad
    have z:u=0:=funext (fun i=>(Binary60.Low.bitCases _).resolve_right (bad i))
    rw [z,show wt (0:Word 6)=0 by decide] at wu
    omega
  have off:∃ j,u j=0:=by
    by_contra! bad
    have z:u=1:=funext (fun i=>(Binary60.Low.bitCases _).resolve_left (bad i))
    rw [z,show wt (1:Word 6)=6 by decide] at wu
    omega
  obtain ⟨i,hi⟩:=on
  obtain ⟨j,hj⟩:=off
  have check (a:Fin 6) (x:Word 6):dot (unit 6 a) x=x a:=by
    simp [dot,unit,Pi.single_apply,ite_mul]
  have left:checksOf u (unit 6 i)=(1,0):=by
    rw [check_eval,check,check,Pi.add_apply,Pi.one_apply,hi]
    decide
  have right:checksOf u (unit 6 j)=(0,1):=by
    rw [check_eval,check,check,Pi.add_apply,Pi.one_apply,hj]
    decide
  have sur:Function.Surjective (checksOf u):=by
    intro ⟨a,b⟩
    refine ⟨a • unit 6 i+b • unit 6 j,?_⟩
    rw [map_add,map_smul,map_smul,left,right]
    ext <;> simp
  have dim:=(checksOf u).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,Module.finrank_fin_fun] at dim
  have p (x:Word 6):dot (T.eval x) (1:Word 6)=0:=by
    have t:((wt (T.eval x)):F)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (ev x)
    simpa only [wt,norm_eq_sum,dot,Pi.one_apply,mul_one,Nat.cast_sum,ZMod.natCast_zmod_val] using t
  refine ⟨u,wu,Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro y ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [check_eval,dot_comm (T.eval x) u,ort,dot_add_right,
      dot_comm (T.eval x) u,ort,p,zero_add]
    rfl
  · rw [rank]
    have a:Module.finrank F F=1:=Module.finrank_self F
    rw [a] at dim
    omega

end Binary57.Chart.ExcessEvaluation
