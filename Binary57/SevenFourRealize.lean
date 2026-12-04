import Binary57.SevenFourBlocks
import Binary57.Seven4Data
import Binary57.QuadraticBasisExt
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic PairNormal
open LocalPrices.Seven4 (v)
open Binary60.Low (mulDeg coordDeg addDeg)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def seven4Q (t:F) (x:Word 6):F:=
  x 0*x 1+x 3*x 4+x 2*x 3+x 2*x 4+x 0*x 5+x 1*x 5+t*x 1*x 3

theorem seven4Q_deg (t:F):degreeLE 2 (seven4Q t):=by
  have mul (i j:Fin 6):degreeLE 2 (fun x:Word 6=>x i*x j):=mulDeg 1 1 (coordDeg i) (coordDeg j)
  have base:=addDeg 2 (addDeg 2 (addDeg 2 (addDeg 2 (addDeg 2 (mul 0 1) (mul 3 4)) (mul 2 3)) (mul 2 4)) (mul 0 5)) (mul 1 5)
  rcases Binary60.Low.bitCases t with b|b
  · have e:seven4Q t=(fun x=>x 0*x 1+x 3*x 4+x 2*x 3+x 2*x 4+x 0*x 5+x 1*x 5):=by
      funext x; rw [seven4Q,b,zero_mul,zero_mul,add_zero]
    rw [e]; exact base
  · have e:seven4Q t=(fun x=>x 0*x 1+x 3*x 4+x 2*x 3+x 2*x 4+x 0*x 5+x 1*x 5+x 1*x 3):=by
      funext x; rw [seven4Q,b,one_mul]
    rw [e]; exact addDeg 2 base (mul 1 3)

def modelMarks4 (i:Fin 7):Word 6:=pt (#[1,5,2,6,8,40,16][i.val]!)
def modelEval4 (x:Word 6):ℕ:=
  ∑ i:Fin 7,(seven4Q 1 (x+modelMarks4 i)+seven4Q 1 x+seven4Q 1 (modelMarks4 i)).val

theorem height4 : ∀ x:Word 6,x≠0→v x=(modelEval4 x:ℤ)-3+2*((seven4Q 1 x).val:ℤ) := by decide +kernel

theorem coordinate_by_axes (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (X:Word 6≃ₗ[F] Word 6) (c:F)
    (onAxes:∀ i,D.qBase (X (unit 6 i))=0)
    (onPair:∀ i j,D.quotientPair (X (unit 6 i)) (X (unit 6 j))=seven4Q c (unit 6 i+unit 6 j)):
    ∀ x,D.qBase (X x)=seven4Q 1 x := by
  let q:=fun x=>D.qBase (X x)
  let B:DualPair (Word 6):=X.toLinearMap.dualMap.comp (D.quotientPair.comp X.toLinearMap)
  have q0:q 0=0:=by simp [q,qBase,halfBit]
  have ad (x y:Word 6):q (x+y)=q x+q y+B x y:=by
    unfold q; rw [map_add,D.base_add_symm ev]; rfl
  let F0 := CodeArithmetic.polarMap (seven4Q_deg c)
  let R : DualPair (Word 6) := {
    toFun := fun x=>Binary60.dotLin (F0 x)
    map_add' := by
      intro x y; apply LinearMap.ext; intro t
      change dot t (F0 (x+y))=dot t (F0 x)+dot t (F0 y)
      rw [map_add,dot_add_right]
    map_smul' := by
      intro r x
      rcases Binary60.Low.bitCases r with rfl|rfl
      · rw [zero_smul,map_zero,RingHom.id_apply,zero_smul]
        apply LinearMap.ext; intro t; change dot t 0=0; simp [dot]
      · simp }
  have zero : ∀ c:F,seven4Q c 0=0:=by decide
  have ra := hasPolar_of_degree (seven4Q_deg c)
  have rE (x y:Word 6):seven4Q c (x+y)=seven4Q c x+seven4Q c y+R x y:=by
    have e:=ra y x
    rw [zero,add_zero,add_comm y x,add_comm (seven4Q c y) (seven4Q c x)] at e
    exact e
  have ax : ∀ c:F,∀ i:Fin 6,seven4Q c (unit 6 i)=0:=by decide
  have a (i:Fin 6):q (unit 6 i)=0:=onAxes i
  have h:=ScalarLinear.quadratic_basis_ext q (seven4Q c) B R ad rE q0 (zero c)
    (fun i=>(onAxes i).trans (ax c i).symm)
    (fun i j=>by rw [ad,a,a,zero_add,zero_add]; exact onPair i j)
  have s (x:Word 6):D.qBase (X x)=seven4Q c x:=congrFun h x
  have gauss:=Equiv.sum_comp X.toEquiv (fun x=>sign (D.qBase x))
  have gg:=D.sign_plane hk ev (by omega : delta C≠128)
  rw [br] at gg
  change (∑ x,sign (D.qBase (X x)))=_ at gauss
  simp only [s,gg] at gauss
  have yc:c=1:=by
    rcases Binary60.Low.bitCases c with z|z
    · rw [z,show (∑ x:Word 6,sign (seven4Q 0 x))=0 by decide +kernel] at gauss
      omega
    · exact z
  simpa only [yc] using s

 

theorem attach_seven4 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=7)
    (X:Word 6≃ₗ[F] Word 6) (p:Equiv.Perm (Fin 7))
    (q:∀ x,D.qBase (X x)=seven4Q 1 x)
    (mark:∀ i:Fin 7,X (modelMarks4 i)=D.markedAt m (p i)) : Nonempty (MassModel D v) := by
  have evl (x:Word 6):D.aConst (X x)=modelEval4 x:=by
    rw [←D.site_weight m,wt,norm_eq_sum,←Equiv.sum_comp p (fun i=>(D.siteEval m (X x) i).val)]
    apply Finset.sum_congr rfl; intro i _
    rw [D.markedAt_eval m hr,←mark]
    have h:=D.base_add_symm ev (X (modelMarks4 i)) (X x)
    rw [←map_add,add_comm (modelMarks4 i) x,q,q,q] at h
    have b (x:F):x+x=0:=CharTwo.add_self_eq_zero _
    have s: D.quotientPair (X (modelMarks4 i)) (X x)=
        seven4Q 1 (x+modelMarks4 i)+seven4Q 1 x+seven4Q 1 (modelMarks4 i):=by
      linear_combination -h - b (seven4Q 1 x) - b (seven4Q 1 (modelMarks4 i))
    exact congrArg ZMod.val s
  refine ⟨⟨X,fun x nz=>?_⟩⟩
  have H:=D.heights_plane hk ev (by omega) (X x)
  change 2*D.layerMass (X x)=_ at H
  rw [m,q,evl] at H
  rw [height4 x nz]
  omega
end Binary57.Chart.SevenEval
