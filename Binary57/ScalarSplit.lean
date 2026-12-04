import Binary57.MassModel
import Binary57.ScalarCoefficients
import Binary57.ShiftScalarSignal
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def features (x:Word 5):Word 16:=fun i=>mono (termSet (coefficients5 i)) x
def poly (b:Word 16) (x:Word 5):F:=dot (features x) b
def high (b:Word 16) (x:Word 5):F:=∑ i:Fin 10,features x (i.natAdd 6)*b (i.natAdd 6)
def linPart (b:Word 16) (i:Fin 5):F:=b (i.succ.castAdd 10)

theorem poly_expand (b:Word 16) (x:Word 5) :
    poly b x= high b x+dot x (linPart b)+b 0 := by
  unfold poly high dot
  rw [Fin.sum_univ_add (a:=6) (b:=10),Fin.sum_univ_succ]
  have g (i:Fin 5):features x (i.succ.castAdd 10)=x i:=
    (by decide +kernel : ∀ x:Word 5,∀ i:Fin 5,features x (i.succ.castAdd 10)=x i) x i
  change features x 0*b 0+(∑ i:Fin 5,features x (i.succ.castAdd 10)*b (i.succ.castAdd 10))+_ = _
  have start (x:Word 5):features x 0=1:=(by decide : ∀ x:Word 5,features x 0=1) x
  simp only [start,one_mul,g,linPart]
  abel

theorem high_zero (b:Word 16):high b 0=0:=by
  unfold high
  simp only [show ∀ i:Fin 10,features 0 (i.natAdd 6)=0 by decide,zero_mul,Finset.sum_const_zero]

def embed : Word 5→ₗ[F] (Word 5×F):=LinearMap.inl _ _ _

 
theorem slice_difference (f:(Word 5×F)→F) (d:degreeLE 2 f) (e:F) :
    ∃ r:Word 5,∀ x,f (x,e+1)-f (x,e)=dot x r+(f (0,e+1)-f (0,e)) := by
  let a:(Word 5×F):=(0,1)
  have deg:degreeLE 1 (diff a f):=d a
  have t := Binary60.Low.translateDeg 1 (0,e) deg
  have c := degree_precomp 1 embed.toAddMonoidHom _ t
  have eq (x:Word 5):diff a f (embed x+(0,e))=f (x,e+1)-f (x,e):=by
    change f ((x,0)+(0,e)+(0,1))-f ((x,0)+(0,e))=_
    simp
  change degreeLE 1 (fun x:Word 5=>diff a f (embed x+(0,e))) at c
  rw [show (fun x:Word 5=>diff a f (embed x+(0,e)))=(fun x=>f (x,e+1)-f (x,e)) from funext eq] at c
  exact Binary60.affine_character c

def phaseLinear (r:Word 5) (c:F) : (Word 5×F)→ₗ[F] F where
  toFun p := dot p.1 r+p.2*c
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,dot_add_left]; ring
  map_smul' b x := by
    change dot (b • x.1) r+(b*x.2)*c = b*(dot x.1 r+x.2*c)
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]
    ring

theorem normalized_quadratic (f:(Word 5×F)→F) (d:degreeLE 2 f) (e:F) :
    ∃ (b:Word 16) (p:(Word 5×F)→ₗ[F] F),
      (∀ x:Word 5,f (x,e)=poly b x) ∧
      (∀ x:Word 5,f (x,e+1)+p (x,e+1)=high b x+(if e=1 then f (0,0) else 0)) := by
  have df : degreeLE 2 (fun x:Word 5=>f (x,e)) := by
    have p:=degree_precomp 2 embed.toAddMonoidHom _ (Binary60.Low.translateDeg 2 (0,e) d)
    have eq (x:Word 5):embed x+(0,e)=(x,e):=by change (x,0)+(0,e)=_; simp
    change degreeLE 2 (fun x:Word 5=>f (embed x+(0,e))) at p
    simp only [eq] at p
    exact p
  obtain ⟨b,b_eq⟩:=coefficient_vector5 _ df
  have rep (x:Word 5):f (x,e)=poly b x:=b_eq x
  obtain ⟨r,reg⟩:=slice_difference f d e
  let c:=b 0+(f (0,e+1)-f (0,e))
  refine ⟨b,phaseLinear (r+linPart b) c,rep,fun x=>?_⟩
  have law:=reg x
  rw [rep,poly_expand] at law
  have cval:c=f (0,e+1):=by
    dsimp only [c]
    rw [rep 0,poly_expand,high_zero,show dot (0:Word 5) (linPart b)=0 by simp [dot],zero_add,zero_add]
    abel
  change f (x,e+1)+(dot x (r+linPart b)+(e+1)*c)=_
  rw [dot_add_right]
  have fodd:f (x,e+1)=high b x+dot x (r+linPart b)+c:=by
    rw [dot_add_right]
    dsimp only [c]
    linear_combination law
  rw [fodd,dot_add_right]
  have fpart : f (0,e+1) + (e+1)*f (0,e+1) = (if e=1 then f (0,0) else 0) := by
    rcases Binary60.Low.bitCases e with rfl|rfl
    · simp only [zero_add,one_mul,CharTwo.add_self_eq_zero,zero_ne_one,ite_false]
    · rw [show (1:F)+1=0 by decide]
      simp
  calc
    high b x + (dot x r + dot x (linPart b)) + c +
        (dot x r + dot x (linPart b) + (e+1)*c)
      = high b x+(c+(e+1)*c) :=
        (by decide : ∀ s t c d:F,s+t+c+(t+d)=s+(c+d)) _ _ _ _
    _ = _ := by rw [cval,fpart]
end Binary57.LocalPrices
