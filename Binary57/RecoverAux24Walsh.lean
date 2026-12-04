import Binary57.Aux24Incidences
import Binary57.ThirteenFortyEmbedding
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxHeartbeats 1400000

variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem aux24_recover_walsh (hr:Module.finrank F (radical C)=2)
    (L:Submodule F (Word 6)) (Q:L→F) (q0:Q 0=0)
    (g:Word 6→F) (mg:mass g=24)
    (iL:∀ p:L,p.val≠0→D.multEval (fun y=>((g y).val:ℤ)) p.val=16-8*(Q p).val)
    (oL:∀ p∉L,D.multEval (fun y=>((g y).val:ℤ)) p=12) :
    (∀ p:L,D.FT (fun x=>sign (g x)) p.val=16*sign (Q p)) ∧
    (∀ p∉L,D.FT (fun x=>sign (g x)) p=0) := by
  constructor
  · intro p
    by_cases z:p.val=0
    · have z0:p=0:=Subtype.ext z
      subst p
      rw [q0]
      have e:=signed_weight g
      have s:(∑ x,((g x).val:ℤ))=(mass g:ℤ):=(Nat.cast_sum _ _).symm
      rw [s,mg] at e
      norm_num at e
      simpa only [FT,pk,Submodule.coe_zero,map_zero,LinearMap.zero_apply,
        show sign (0:F)=1 by decide,mul_one] using e
    · have e:=D.evaluation_from_walsh hr g p.val z
      rw [mg,iL p z] at e
      have s:sign (Q p)=1-2*((Q p).val:ℤ):=(by decide : ∀ a:F,sign a=1-2*(a.val:ℤ)) _
      rw [s]
      omega
  · intro p np
    have nz:p≠0:=fun e=>np (e ▸ L.zero_mem)
    have e:=D.evaluation_from_walsh hr g p nz
    rw [mg,oL p np] at e
    omega

end Binary57.Chart
