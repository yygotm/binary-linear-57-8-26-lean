import Binary57.OrthogonalProduct
import Binary57.FiveEvenGramModel
import Binary57.QuadraticEquiv
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def anis (x:Word 2):F:=x 0+x 1+x 0*x 1
def hyp4 (x:Word 4):F:=x 0*x 1+x 2*x 3
def join2 (a b:Word 6):Word 2→ₗ[F] Word 6:=
  (LinearMap.proj (0:Fin 2)).smulRight a+(LinearMap.proj (1:Fin 2)).smulRight b

theorem anisotropic_split4 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (a b:Word 6) (a1:D.qBase a=1) (b1:D.qBase b=1) (ab:D.quotientPair a b=1) :
    ∃ E:(Word 2×Word 4)≃ₗ[F] Word 6,
      E (Isotropic.unit 2 0,0)=a ∧ E (Isotropic.unit 2 1,0)=b ∧
      ∀ p w,D.qBase (E (p,w))=anis p+hyp4 w := by
  let U:=join2 a b
  have eq (x:Word 2):U x=x 0 • a+x 1 • b:=rfl
  have sym (a b:Word 6):D.quotientPair a b=D.quotientPair b a := dot_comm _ _
  have alt (x:Word 6):D.quotientPair x x=0:=alternating ev (D.word x 0)
  have a0:U (Isotropic.unit 2 0)=a:=by rw [eq]; simp [Isotropic.unit,Pi.single_apply]
  have b0:U (Isotropic.unit 2 1)=b:=by rw [eq]; simp [Isotropic.unit,Pi.single_apply]
  have evalU (x:Word 2) : Isotropic.eval D.quotientPair U (U x)=fun i=>x (1-i) := by
    funext i
    change D.quotientPair (U (Isotropic.unit 2 i)) (U x)=_
    rw [eq x]
    fin_cases i
    · change D.quotientPair (U (Isotropic.unit 2 0)) (x 0 • a+x 1 • b)=x 1
      rw [a0,map_add,map_smul,map_smul,alt,ab,smul_zero,zero_add,smul_eq_mul,mul_one]
    · change D.quotientPair (U (Isotropic.unit 2 1)) (x 0 • a+x 1 • b)=x 0
      rw [b0,map_add,map_smul,map_smul,show D.quotientPair b a=1 from (sym _ _).trans ab,alt,
        smul_zero,add_zero,smul_eq_mul,mul_one]
  have inj:Function.Injective ((Isotropic.eval D.quotientPair U).comp U):=by
    intro x y t
    change Isotropic.eval D.quotientPair U (U x)=Isotropic.eval D.quotientPair U (U y) at t
    rw [evalU,evalU] at t
    funext i
    fin_cases i
    · exact congrFun t (1:Fin 2)
    · exact congrFun t (0:Fin 2)
  let W:Submodule F (Word 6):=(Isotropic.eval D.quotientPair U).ker
  have dim:Module.finrank F W=4:=by
    have h:=split_dim D.quotientPair U inj
    rw [Module.finrank_fin_fun] at h
    change 2+Module.finrank F W=6 at h
    omega
  let B:DualPair W:=restrictPair D.quotientPair W
  have non:Function.Injective B:=by
    intro x y z
    have w (t:W):D.quotientPair x.val t.val=D.quotientPair y.val t.val := by
      have e:(B x) t=(B y) t := congrArg (fun a : Module.Dual F W => a t) z
      exact e
    exact complement_identify D.quotientPair U (D.quotientPair_inj hr) sym inj x y w
  have qU (x:Word 2):D.qBase (U x)=anis x:=by
    rw [eq,D.base_add_symm ev]
    rcases Binary60.Low.bitCases (x 0) with a'|a' <;> rcases Binary60.Low.bitCases (x 1) with b'|b'
    all_goals simp [a',b',anis,a1,b1,ab,show D.qBase 0=0 by simp [qBase,halfBit]]
  have sig:=gauss_product D.quotientPair U inj D.qBase sym (D.base_add_symm ev)
  have z : (∑ x:Word 2,sign (anis x))= -2 := by decide +kernel
  change (∑ x:Word 6,sign (D.qBase x))=(∑ x:Word 2,sign (D.qBase (U x)))*_ at sig
  simp only [qU,z] at sig
  have total:=D.sign_plane hk ev (by omega : delta C≠128)
  rw [br] at total
  have Wsig:(∑ x:W,sign (D.qBase x.val))=4:=by change (∑ x:Word 6,sign (D.qBase x))= -2 * ∑ x:W,sign (D.qBase x.val) at sig; omega
  obtain ⟨j,jlaw⟩:=standard_exists 2 W B (fun x=>alt x.val) (fun x y=>sym x.val y.val) non dim
  let P:DualPair (Word 4):=j.toLinearMap.dualMap.comp (B.comp j.toLinearMap)
  have p_inj:Function.Injective P:=by
    intro x y eq; apply j.injective; apply non
    exact (LinearMap.dualMap_injective_of_surjective (f:=j.toLinearMap) j.surjective) eq
  let q (x:Word 4):F:=D.qBase (j x).val
  have q0:q 0=0:=by dsimp [q]; simp [qBase,halfBit]
  have qb (x y:Word 4):q (x+y)=q x+q y+P x y:=by
    change D.qBase (j (x+y)).val=_
    rw [map_add,Submodule.coe_add,D.base_add_symm ev]
    rfl
  have h4 : ∀ x y:Word 4,hyp4 (x+y)=hyp4 x+hyp4 y+stdPair 2 0 x y := by decide +kernel
  have sg:(∑ x:Word 4,sign (q x))=4:=(Equiv.sum_comp j.toEquiv (fun x:W=>sign (D.qBase x.val))).trans Wsig
  obtain ⟨J,QJ⟩:=refinement_equiv P (fun x=>alt (j x).val) (fun x y=>sym (j x).val (j y).val) p_inj
    q hyp4 q0 (by decide) qb (fun x y=>(h4 x y).trans (by rw [show P x y=stdPair 2 0 x y from jlaw x y]))
    ((by decide : (∑ x:Word 4,sign (hyp4 x))=4).trans sg.symm) (by rw [sg]; decide)
  let e:Word 4≃ₗ[F] W:=J.trans j
  let E: (Word 2×Word 4)≃ₗ[F] Word 6 :=
    ((LinearEquiv.refl F (Word 2)).prodCongr e).trans (splitNondeg D.quotientPair U inj)
  have rt (p:Word 2) (w:Word 4):E (p,w)=U p+(e w).val:=rfl
  refine ⟨E,?_,?_,fun p w=>?_⟩
  · rw [rt,a0,map_zero,Submodule.coe_zero,add_zero]
  · rw [rt,b0,map_zero,Submodule.coe_zero,add_zero]
  have h: D.quotientPair (U p) (e w).val=0:=by
    rw [sym,eval_total D.quotientPair U sym,
      show Isotropic.eval D.quotientPair U (e w).val=0 from (e w).property]
    simp [dot]
  rw [rt,D.base_add_symm ev,qU,h,add_zero]
  exact congrArg (anis p+·) (QJ w)
end Binary57.Chart
