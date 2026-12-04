import Binary57.SixAuxDual
import Binary57.SixAuxBlockChart
namespace Binary57.Chart.SixOddRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

def edge (i:Fin 5):Word 6:=unit 6 i.castSucc+unit 6 5

theorem edge_decomp : ∀ u:Word 6,2∣wt u→
    (∑ i:Fin 5,u i.castSucc • edge i)=u :=by decide +kernel

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixOddRankFive D T)

theorem odd_check (ev:∀ x:C,2∣wt x.val) (rank:Module.finrank F T.eval.range=5)
    (par:∀ x,2∣wt (T.eval x)):
    ∃ a:Word 6, (wt a=1 ∨ wt a=3) ∧ ∀ x,D.quotientPair H.z x=dot (T.eval x) a :=by
  obtain ⟨a,law⟩:=D.evaluation_check T ev H.z H.ker
  have odd:dot (1:Word 6) a=1:=by rw [←H.sum_image,←law,H.pair]
  obtain ⟨b,wt,s⟩:=D.short_odd_check T a par odd
  exact ⟨b,wt,fun x=>(law x).trans (s x).symm⟩

theorem word_two_coords (p:Word 2):p=p 0 • unit 2 0+p 1 • unit 2 1:=
  (decompose p).symm.trans (by rw [Fin.sum_univ_two])

noncomputable def evalSection : Word 4→ₗ[F] Word 6 :=
  T.eval.comp (H.coordinates.toLinearMap.comp (LinearMap.inr F (Word 2) (Word 4)))

theorem eval_coordinates (p:Word 2) (w:Word 4):
    T.eval (H.coordinates (p,w))=H.evalSection w+p 1 • 1 :=by
  have hz:H.z∈T.eval.ker:=(H.ker H.z).mpr (Or.inr rfl)
  have ez:T.eval (H.coordinates (unit 2 0,0))=0:=by
    rw [H.point_z]
    exact LinearMap.mem_ker.mp hz
  have es:T.eval (H.coordinates (unit 2 0+unit 2 1,0))=1:=by rw [H.point_s,H.sum_image]
  have e1:T.eval (H.coordinates (unit 2 1,0))=1:=by
    rw [show (unit 2 0+unit 2 1,(0:Word 4))=(unit 2 0,0)+(unit 2 1,0) by simp,
      map_add,map_add,ez,zero_add] at es
    exact es
  conv_lhs => rw [show (p,w)=(0,w)+(p 0 • (unit 2 0,(0:Word 4)))+
      (p 1 • (unit 2 1,(0:Word 4))) by
    apply Prod.ext
    · simpa only [Prod.fst_add,Prod.smul_fst,zero_add] using word_two_coords p
    · simp]
  rw [map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,e1,ez,smul_zero,add_zero]
  rfl

theorem evalSection_check (ev:∀ x:C,2∣wt x.val) (a:Word 6) (law:∀ x,D.quotientPair H.z x=dot (T.eval x) a) (w:Word 4):
    dot (H.evalSection w) a=0:=by
  have ez:H.coordinates (unit 2 0,0)=H.z:=H.point_z
  have e:=law (H.coordinates (0,w))
  change dot (T.eval (H.coordinates (0,w))) a=0
  rw [←e,←ez]
  have p (ev:∀ x:C,2∣wt x.val):D.quotientPair (H.coordinates (unit 2 0,0)) (H.coordinates (0,w))=0:=by
    have z:=D.base_add_symm ev (H.coordinates (unit 2 0,0)) (H.coordinates (0,w))
    rw [←map_add,show (unit 2 0,(0:Word 4))+((0:Word 2),w)=(unit 2 0,w) by simp,
      H.form,H.form,H.form] at z
    have k:hyper (unit 2 0)=0:=by decide
    have k0:hyper 0=0:=by decide
    have l:ell4 0=0:=by decide
    simp only [k,k0,l,zero_add,add_zero] at z
    have e:ell4 w=ell4 w+D.quotientPair (H.coordinates (unit 2 0,0)) (H.coordinates (0,w)):=z
    exact (by decide : ∀ x y:F,x=x+y→y=0) _ _ e
  exact p ev

end Binary57.Chart.SixOddRankFive
