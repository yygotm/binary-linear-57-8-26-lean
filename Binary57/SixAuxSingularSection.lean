import Binary57.SixAuxSingularKernel
import Binary57.SixAuxOddCheck
namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixSingRankFive D T)

noncomputable def evalSection : Word 4→ₗ[F] Word 6:=
  ((Binary57.Cost.permute H.e).toLinearMap.comp T.eval).comp
    (H.E.toLinearMap.comp (LinearMap.inr F (Word 2) (Word 4)))

theorem section_check (ev:∀ x:C,2∣wt x.val) (w:Word 4):dot (H.evalSection w) firstPair=0:=by
  change dot (Binary57.Cost.permute H.e (T.eval (H.E (0,w)))) firstPair=0
  rw [←H.pairLaw,←H.Ez]
  have e:=D.base_add_symm ev (H.E (unit 2 0,0)) (H.E (0,w))
  rw [←map_add,show (unit 2 0,(0:Word 4))+((0:Word 2),w)=(unit 2 0,w) by simp,
    H.form,H.form,H.form] at e
  simp only [show hyper (unit 2 0)=0 by decide,show hyper 0=0 by decide,show ell4 0=0 by decide,zero_add] at e
  exact (by decide : ∀ x y:F,x=x+y→y=0) _ _ e

theorem section_injective : Function.Injective H.evalSection :=by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w e
  have z:Binary57.Cost.permute H.e (T.eval (H.E (0,w)))=0:=e
  have ke:H.E (0,w)∈T.eval.ker:=LinearMap.mem_ker.mpr
    ((Binary57.Cost.permute H.e).map_eq_zero_iff.mp z)
  rcases (H.ker _).mp ke with t|t
  · exact congrArg Prod.snd (H.E.map_eq_zero_iff.mp t)
  · rw [←H.Ez] at t
    exact congrArg Prod.snd (H.E.injective t)

theorem eval_chart (r:Word 2) (w:Word 4):
    Binary57.Cost.permute H.e (T.eval (H.E (r,w)))=H.evalSection w+r 1 • referenceSix:=by
  let P:=((Binary57.Cost.permute H.e).toLinearMap.comp T.eval).comp H.E.toLinearMap
  change P (r,w)=_
  have ea:P (unit 2 0,0)=0:=by
    change Binary57.Cost.permute H.e (T.eval (H.E (unit 2 0,0)))=0
    rw [H.Ez,LinearMap.mem_ker.mp ((H.ker H.z).mpr (Or.inr rfl)),map_zero]
  have eb:P (unit 2 1,0)=referenceSix:=by
    change Binary57.Cost.permute H.e (T.eval (H.E (unit 2 1,0)))=_
    rw [H.Er,H.refLaw]
  have decomp:(r,w)=(0,w)+(r 0 • (unit 2 0,(0:Word 4)))+
      (r 1 • (unit 2 1,(0:Word 4))):=by
    apply Prod.ext
    · simpa only [Prod.fst_add,Prod.smul_fst,zero_add] using SixOddRankFive.word_two_coords r
    · simp
  calc
    P (r,w)=P ((0,w)+(r 0 • (unit 2 0,(0:Word 4)))+(r 1 • (unit 2 1,(0:Word 4)))):=congrArg P decomp
    _=H.evalSection w+r 1 • referenceSix:=by
      rw [map_add,map_add,map_smul,map_smul,ea,eb,smul_zero,add_zero]
      rfl

def evenCuts : Submodule F (Word 6) :=
  ((Binary60.dotLin firstPair).prod (Binary60.dotLin 1)).ker

theorem even_cuts_dim:Module.finrank F evenCuts=4:=by
  let M:Word 6→ₗ[F] (F×F):=(Binary60.dotLin firstPair).prod (Binary60.dotLin 1)
  have s:Function.Surjective M:=by
    intro y
    exact (by decide +kernel : ∀ y:F×F,∃ x:Word 6,
      ((Binary60.dotLin firstPair).prod (Binary60.dotLin 1)) x=y) y
  have e:=M.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s,finrank_top,Module.finrank_fin_fun,Module.finrank_prod,Module.finrank_self] at e
  change 1+1+Module.finrank F evenCuts=6 at e
  omega

theorem section_range (ev:∀ x:C,2∣wt x.val) (par:∀ x,2∣wt (T.eval x)):
    H.evalSection.range=evenCuts:=by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨w,rfl⟩
    rw [evenCuts,LinearMap.mem_ker]
    change (dot (H.evalSection w) firstPair,dot (H.evalSection w) 1)=(0,0)
    have p:2∣wt (H.evalSection w):=by
      change 2∣wt (Binary57.Cost.permute H.e (T.eval (H.E (0,w))))
      rw [coordinate_permute_wt]
      exact par _
    exact Prod.ext (H.section_check ev w) ((mem_evenSix _).mpr p)
  · rw [LinearMap.finrank_range_of_inj H.section_injective,Module.finrank_fin_fun,even_cuts_dim]

end Binary57.Chart.SixSingRankFive
