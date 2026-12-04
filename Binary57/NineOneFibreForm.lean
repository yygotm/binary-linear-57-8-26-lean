import Binary57.ThreeFibreQuadratic
import Binary60.AffineSlice
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

def fromU : Word 3→ₗ[F] Slice where
  toFun u:=((u 0,0),![u 1,u 2])
  map_add' u v:=by
    exact Prod.ext (Prod.ext rfl (zero_add _).symm) (by funext i; fin_cases i <;> rfl)
  map_smul' b u:=by
    exact Prod.ext (Prod.ext rfl (smul_zero _).symm) (by funext i; fin_cases i <;> rfl)

def fromW : Word 4→ₗ[F] Slice where
  toFun y:=((0,y),0)
  map_add' u v:=by simp
  map_smul' b u:=by simp

def fibre (g:Slice→F) (y:Word 4) (u:Word 3):F:=g (fromW y+fromU u)

theorem quad_fibre (g:Slice→F) (dg:degreeLE 2 g) (y:Word 4):
    degreeLE 2 (fibre g y) := by
  have A:degreeLE 2 (fun x:Slice=>g (x+fromW y)):=Binary60.Low.translateDeg 2 (fromW y) dg
  have B:=degree_precomp (G:=Word 3) (H:=Slice) 2 fromU.toAddMonoidHom _ A
  have eq:fibre g y=(fun x:Word 3=>g (fromU x+fromW y)):=by funext x; rw [fibre,add_comm]
  exact eq.symm ▸ B

theorem fibre_pair (g:Slice→F) (dg:degreeLE 2 g) (y:Word 4) (u v:Word 3):
    dot u (polarMap (quad_fibre g dg y) v)=dot u (polarMap (quad_fibre g dg 0) v) := by
  have f (y:Word 4) : dot u (polarMap (quad_fibre g dg y) v)=
      diff (fromU v) (diff (fromU u) g) (fromW y) := by
    have t:=hasPolar_of_degree (quad_fibre g dg y) u v
    change fibre g y (u+v)=fibre g y u+(fibre g y v+fibre g y 0)+
      dot u (polarMap (quad_fibre g dg y) v) at t
    simp only [fibre,map_add,map_zero,add_zero,add_assoc,add_comm u v] at t
    simp only [diff,add_assoc]
    rw [t]
    have a:=CharTwo.add_self_eq_zero (g (fromW y+fromU v))
    have b:=CharTwo.add_self_eq_zero (g (fromW y))
    linear_combination -b
  rw [f,f,map_zero]
  apply sub_eq_zero.mp
  simpa only [diff,zero_add] using dg (fromU u) (fromU v) (fromW y) 0

theorem fibre_linear (g:Slice→F) (dg:degreeLE 2 g) (u:Word 3):
    degreeLE 1 (fun y:Word 4=>fibre g y u+fibre g y 0) := by
  have eq:(fun y:Word 4=>fibre g y u+fibre g y 0)=(fun y:Word 4=>diff (fromU u) g (fromW y)):=by
    funext y
    simp only [fibre,map_zero,add_zero,diff]
    rw [sub_eq_add_neg,show ∀ x:F,-x=x by decide]
  rw [eq]
  exact degree_precomp (G:=Word 4) (H:=Slice) 1 fromW.toAddMonoidHom _ (dg (fromU u))

theorem outside_fibre_form (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) :
    ∃ (c l a b:Word 4→F) (p q s:F),
      degreeLE 1 l ∧ degreeLE 1 a ∧ degreeLE 1 b ∧
      ∀ (y:Word 4) (u:Word 3),
        heightParity (D.word (M.e (bits2 (u 0) 1,y)) ![u 1,u 2]).val=
          ThreeFibre.value (c y) (hyp4 y+l y) (a y) (b y) p q s u := by
  obtain ⟨G,g,law⟩:=M.outside_quadratic ev hr
  let e:=unit 3
  let p (i j:Fin 3):F:=dot (e i) (polarMap (quad_fibre G g 0) (e j))
  let k (i:Fin 3) (y:Word 4):F:=fibre G y (e i)+fibre G y 0
  let c (y:Word 4):F:=spike4 y+fibre G y 0
  refine ⟨c,k 0,k 1,k 2,p 0 1,p 0 2,p 1 2,fibre_linear G g _,fibre_linear G g _,fibre_linear G g _,fun y u=>?_⟩
  have h:=law (((u 0,y),![u 1,u 2]):Slice)
  have coord:((u 0,y),![u 1,u 2])=fromW y+fromU u:=by
    exact Prod.ext (Prod.ext (zero_add _).symm (add_zero _).symm) (zero_add _).symm
  change heightParity (D.word (M.e (bits2 (u 0) 1,y)) ![u 1,u 2]).val=
    spike4 y+u 0*hyp4 y+G ((u 0,y),![u 1,u 2]) at h
  rw [h,coord]
  change _+fibre G y u=_
  have eQ:=ThreeFibre.quadratic_coefficients (fibre G y) (quad_fibre G g y) u
  dsimp only at eQ
  simp only [fibre_pair G g y] at eQ
  change fibre G y u=ThreeFibre.value (fibre G y 0) (k 0 y) (k 1 y) (k 2 y) (p 0 1) (p 0 2) (p 1 2) u at eQ
  rw [eQ]
  simp only [ThreeFibre.value,c,add_mul]
  rw [mul_comm (hyp4 y) (u 0)]
  abel
end Binary57.Chart.OneProjection
