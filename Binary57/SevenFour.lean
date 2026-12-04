import Binary57.SevenEval
import Binary57.PairwiseOneEval
import Binary57.OrthogonalProduct
import Binary57.FiveEvenGramModel
import Binary57.TranspositionProjection
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open Binary57.Marks.StarFrame (Q4 modelPair)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1350000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def fourAxis (l:ℕ) (i:Fin 4):Fin 6:=if l=3 then i.natAdd 2 else i.castAdd 2
def fourEmbed (l:ℕ):Word 4→ₗ[F] Word 6:=combinePoints (fun i=>unit 6 (fourAxis l i))

theorem four_embed_unit (l:ℕ) (i:Fin 4):fourEmbed l (unit 4 i)=unit 6 (fourAxis l i):=by
  unfold fourEmbed; rw [combine_eq]; simp [unit,Pi.single_apply,ite_smul]

theorem four_eval_small (l:ℕ) (alt:l=3 ∨ l=5) :
    (∀ i:Fin 4,unit 6 (fourAxis l i)≠0 ∧ wt (SevenEval.code l (unit 6 (fourAxis l i)))≤2) ∧
    (∀ i j:Fin 4,i≠j→
      let x:=unit 6 (fourAxis l i)+unit 6 (fourAxis l j)
      x≠0 ∧ wt (SevenEval.code l x)≤2) := by rcases alt with rfl|rfl <;> decide +kernel

def modelB : DualPair (Word 4) where
  toFun x := {
    toFun := modelPair x
    map_add' u v := dot_add_right _ _ _
    map_smul' c u := by
      rcases Binary60.Low.bitCases c with rfl|rfl <;> simp [modelPair,dot] }
  map_add' x y := by
    apply LinearMap.ext; intro z
    change modelPair (x+y) z=modelPair x z+modelPair y z
    have k:(fun i=>Marks.StarFrame.link i (x+y))=(fun i=>Marks.StarFrame.link i x)+(fun i=>Marks.StarFrame.link i y):=by
      funext i; exact dot_add_right _ _ _
    unfold modelPair
    rw [k,dot_add_left]
  map_smul' c x := by
    rcases Binary60.Low.bitCases c with rfl|rfl
    · apply LinearMap.ext; intro y
      change modelPair (0 • x) y=(0:F) • modelPair x y
      simp [modelPair,Marks.StarFrame.link,dot]
    · simp

theorem seven_four_form (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=7)
    (l:ℕ) (alt:l=3 ∨ l=5) (e:Equiv.Perm (Fin 7)) (J:Word 6≃ₗ[F] Word 6)
    (law:∀ x,SevenEval.perm e (D.siteEval m (J x))=SevenEval.code l x) :
    let U:=J.toLinearMap.comp (fourEmbed l)
    (∀ x,D.qBase (U x)=Q4 x) ∧
    (∀ x y,D.quotientPair (U x) (U y)=modelPair x y) ∧
    Function.Injective ((Isotropic.eval D.quotientPair U).comp U) := by
  dsimp only
  let U:=J.toLinearMap.comp (fourEmbed l)
  have wtLaw (x:Word 6):wt (D.siteEval m (J x))=wt (SevenEval.code l x):=by rw [←law,SevenEval.wt_perm]
  have q1 (x:Word 6) (nz:x≠0) (w:wt (SevenEval.code l x)≤2):D.qBase (J x)=1:=
    D.seven_low_words m hk hd ev (by omega) _ (J.map_ne_zero_iff.mpr nz) ((wtLaw x).symm ▸ w)
  have p (i:Fin 4):U (unit 4 i)=J (unit 6 (fourAxis l i)):=by
    change J (fourEmbed l (unit 4 i))=_
    rw [four_embed_unit]
  have small:=four_eval_small l alt
  have axis (i:Fin 4):D.qBase (U (unit 4 i))=1:=by
    rw [p]; exact q1 _ (small.1 i).1 (small.1 i).2
  have pair (i j:Fin 4) (ne:i≠j): D.qBase (U (unit 4 i+unit 4 j))=1:=by
    rw [map_add,p,p,←map_add]
    exact q1 _ (small.2 i j ne).1 (small.2 i j ne).2
  let B:DualPair (Word 4):=U.dualMap.comp (D.quotientPair.comp U)
  have gram (i j:Fin 4): B (unit 4 i) (unit 4 j)=modelB (unit 4 i) (unit 4 j):=by
    change _=modelPair (unit 4 i) (unit 4 j)
    have ref:∀ a b:Fin 4,modelPair (unit 4 a) (unit 4 b)=(if a=b then 0 else 1):=by decide +kernel
    rw [ref]
    change D.quotientPair (U (unit 4 i)) (U (unit 4 j))=_
    by_cases eq:i=j
    · subst j; rw [if_pos rfl]
      exact Symplectic.alternating ev (D.word _ 0)
    · rw [if_neg eq]
      have t:=pair i j eq
      rwa [map_add,D.base_add_symm ev,axis,axis,show (1:F)+1=0 by decide,zero_add] at t
  have beq:B=modelB:=by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    conv_lhs => rw [←decompose x,←decompose y]
    conv_rhs => rw [←decompose x,←decompose y]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,gram]
  have pull (x y:Word 4):D.quotientPair (U x) (U y)=modelPair x y:=DFunLike.congr_fun (DFunLike.congr_fun beq x) y
  have qadd (x y:Word 4):Q4 (x+y)=Q4 x+Q4 y+modelPair x y:=by
    exact (by decide +kernel : ∀ a b:Word 4,Q4 (a+b)=Q4 a+Q4 b+modelPair a b) x y
  let L:Word 4→+F:={
    toFun:=fun x=>D.qBase (U x)-Q4 x
    map_zero':=by rw [map_zero]; simp [qBase,halfBit,show Q4 0=0 by decide]
    map_add':=fun x y=>by rw [map_add,D.base_add_symm ev,pull,qadd]; abel }
  have L0 (i:Fin 4):L (unit 4 i)=0:=by
    change D.qBase (U (unit 4 i))-Q4 (unit 4 i)=0
    rw [axis,(by decide : ∀ i:Fin 4,Q4 (unit 4 i)=1) i,sub_self]
  refine ⟨fun x=>?_,pull,?_⟩
  · have r:=congrArg L (Isotropic.decompose x)
    have p0 (i:Fin 4):L (x i • unit 4 i)=0:=by
      rcases Binary60.Low.bitCases (x i) with h|h <;> simp [h,L0]
    rw [map_sum] at r; simp only [p0,Finset.sum_const_zero] at r
    exact sub_eq_zero.mp r.symm
  · intro x y eq
    change (fun i:Fin 4=>D.quotientPair (U (unit 4 i)) (U x))=
      (fun i:Fin 4=>D.quotientPair (U (unit 4 i)) (U y)) at eq
    simp only [pull] at eq
    exact (by decide +kernel : Function.Injective (fun x:Word 4=>fun i:Fin 4=>modelPair (unit 4 i) x)) eq

theorem seven_four_perp (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (U:Word 4→ₗ[F] Word 6) (Q:∀ x,D.qBase (U x)=Q4 x)
    (inj:Function.Injective ((Isotropic.eval D.quotientPair U).comp U)) :
    let W:=(Isotropic.eval D.quotientPair U).ker
    Module.finrank F W=2 ∧ (∑ x:W,sign (D.qBase x.val))=2 := by
  have d:=split_dim D.quotientPair U inj
  rw [Module.finrank_fin_fun] at d
  have sum:=gauss_product D.quotientPair U inj D.qBase (fun x y=>dot_comm _ _) (D.base_add_symm ev)
  have t:=D.sign_plane hk ev (by omega : delta C≠128)
  rw [br] at t
  simp only [Q,show (∑ x:Word 4,sign (Q4 x))= -4 by decide +kernel] at sum
  dsimp only
  constructor <;> omega
end Binary57.Chart
