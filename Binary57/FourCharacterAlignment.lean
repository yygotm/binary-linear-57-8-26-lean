import Binary57.NineOneAffinePairs
namespace Binary57.Chart.OneProjection.AffineOmega
open Binary58 BinaryBasics CodeArithmetic Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

def permute4 : Word 4→ₗ[F] Word 4 where
  toFun x:=![x 1,x 0,x 3,x 2]
  map_add' _ _:=by funext i; fin_cases i <;> rfl
  map_smul' _ _:=by funext i; fin_cases i <;> rfl

theorem wPair_dot:∀ x y:Word 4,wPair x y=dot (permute4 x) y:=by decide +kernel

theorem wPair_addL (x y z:Word 4):wPair (x+y) z=wPair x z+wPair y z:=by
  rw [wPair_dot,map_add,dot_add_left,←wPair_dot,←wPair_dot]

theorem wPair_addR (x y z:Word 4):wPair x (y+z)=wPair x y+wPair x z:=by
  rw [wPair_dot,dot_add_right,←wPair_dot,←wPair_dot]

theorem wPair_nz (x:Word 4) (nz:x≠0):∃ y:Word 4,wPair x y=1:=
  (by decide +kernel : ∀ x:Word 4,x≠0→∃ y:Word 4,wPair x y=1) x nz

theorem wPair_scale (a:F) (x y:Word 4):wPair (a • x) y=a*wPair x y:=by
  rcases Binary60.Low.bitCases a with rfl|rfl
  · simp [wPair,zero_add,hyp4,Pi.zero_apply,CharTwo.add_self_eq_zero]
  · simp only [one_smul,one_mul]

def differences (w:Fin 4→Word 4) (i:Fin 3):Word 4:=w 0+w i.succ

theorem differences_independent (j:Fin 4→Fin 6) (hj:Function.Injective j) (x:Word 3) (nx:x≠0):
    (∑ i:Fin 3,x i • differences (omegaPoint ∘ j) i)≠0 := by
  obtain ⟨p,p0,p1,p2,p3⟩:=relabel_four (j 0) (j 1) (j 2) (j 3)
    (fun h=>(by decide : (0:Fin 4)≠1) (hj h)) (fun h=>(by decide : (0:Fin 4)≠2) (hj h))
    (fun h=>(by decide : (0:Fin 4)≠3) (hj h)) (fun h=>(by decide : (1:Fin 4)≠2) (hj h))
    (fun h=>(by decide : (1:Fin 4)≠3) (hj h)) (fun h=>(by decide : (2:Fin 4)≠3) (hj h))
  obtain ⟨A,e⟩:=extend_perm p
  let to6 (i:Fin 4):Fin 6:=i.castLE (by decide)
  have d (i:Fin 4):p (to6 i)=j i:=by fin_cases i <;> first | exact p0 | exact p1 | exact p2 | exact p3
  have a (i:Fin 4):A.eval (omegaPoint (to6 i))=omegaPoint (j i):=by rw [e,d]
  have u (i:Fin 3):differences (omegaPoint ∘ j) i=
      A.linear (differences (omegaPoint ∘ to6) i):=by
    simp only [differences,Function.comp_apply]
    rw [←a,←a,Aff.eval,Aff.eval,map_add]
    have z:A.shift+A.shift=0:=by funext i; exact CharTwo.add_self_eq_zero _
    calc
      _ = (A.linear (omegaPoint (to6 0))+A.linear (omegaPoint (to6 i.succ)))+
          (A.shift+A.shift) := by abel
      _ = _ := by rw [z,add_zero]
  have test:∀ x:Word 3,x≠0→(∑ i:Fin 3,x i • differences (omegaPoint ∘ to6) i)≠0:=
    by dsimp only [to6]; decide +kernel
  simp only [u,←map_smul,←map_sum]
  exact A.linear.map_ne_zero_iff.mpr (test x nx)

def alignment (w:Fin 4→Word 4):Word 4→ₗ[F] Word 3:=
  LinearMap.pi (fun i=> Binary60.dotLin (permute4 (differences w i)))

theorem alignment_rule (w:Fin 4→Word 4) (x:Word 4) (i:Fin 3):
    alignment w x i=wPair (differences w i) x:=by
  rw [wPair_dot,dot_comm]
  rfl

theorem alignment_onto (j:Fin 4→Fin 6) (hj:Function.Injective j):
    Function.Surjective (alignment (omegaPoint ∘ j)) := by
  let A:=alignment (omegaPoint ∘ j)
  apply LinearMap.range_eq_top.mp
  by_contra top
  obtain ⟨l,ne,h⟩:=A.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr top)
  let b:Word 3:=fun i=>l (unit 3 i)
  have repr (x:Word 3):l x=dot b x:=by
    conv_lhs => rw [←decompose x]
    simp only [map_sum,map_smul,dot,b,smul_eq_mul,mul_comm]
  have bz:b≠0:=by
    intro e
    apply ne
    apply LinearMap.ext
    intro x
    rw [repr,e]
    simp [dot]
  let v:=∑ i:Fin 3,b i • differences (omegaPoint ∘ j) i
  have vz:v≠0:=differences_independent j hj b bz
  obtain ⟨y,hy⟩:=wPair_nz v vz
  have zero:l (A y)=0:= h ⟨y,rfl⟩
  rw [repr] at zero
  have eq:wPair v y=dot b (A y):=by
    unfold v
    have f:∀ (S:Finset (Fin 3)),
        wPair (∑ i∈S,b i • differences (omegaPoint ∘ j) i) y=
        ∑ i∈S,b i*wPair (differences (omegaPoint ∘ j) i) y := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [wPair_dot,map_zero,dot]
      | insert i S nh IH => rw [Finset.sum_insert nh,Finset.sum_insert nh,wPair_addL,wPair_scale,IH]
    rw [f Finset.univ,dot]
    simp only [A,alignment_rule]
  rw [eq,zero] at hy
  exact zero_ne_one hy

end Binary57.Chart.OneProjection.AffineOmega
