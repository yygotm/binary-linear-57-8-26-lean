import Binary57.ScalarProfiles
import Binary57.ScalarFit
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def twoMap (a b:Word 2):Word 2→ₗ[F] Word 2:=
  (LinearMap.proj (0:Fin 2)).smulRight a+(LinearMap.proj (1:Fin 2)).smulRight b

theorem dual_basis (perm:Equiv.Perm (Fin 3)) :
    ∃ R:Word 2≃ₗ[F] Word 2,∀ g u,dot (threeDirections (perm g)) (R u)=dot (threeDirections g) u := by
  have h:∀ e:Equiv.Perm (Fin 3),∃ a b:Word 2,
      Function.Injective (twoMap a b) ∧
      ∀ g u,dot (threeDirections (e g)) (twoMap a b u)=dot (threeDirections g) u := by decide +kernel
  obtain ⟨a,b,i,p⟩:=h perm
  exact ⟨LinearEquiv.ofBijective (twoMap a b) ⟨i,Finite.surjective_of_injective i⟩,p⟩

variable {C:BinaryCode 57} (D:Chart C 6 2)

def rechart (R:Word 2≃ₗ[F] Word 2):Chart C 6 2 where
  coords:=((LinearEquiv.refl F (Word 6)).prodCongr R).trans D.coords
  root:=fun t=>D.root (R t)

theorem rechart_word (R:Word 2≃ₗ[F] Word 2) (z:Word 6) (u:Word 2) :
    (rechart D R).word z u=D.word z (R u):=rfl

theorem rechart_restriction (R:Word 2≃ₗ[F] Word 2) (i:Fin 57) :
    (rechart D R).restriction i=(D.restriction i).comp R.toLinearMap.toAddMonoidHom:=rfl

theorem rechart_group (R:Word 2≃ₗ[F] Word 2) (l:Word 2→+F):
    (rechart D R).group (l.comp R.toLinearMap.toAddMonoidHom)=D.group l := by
  ext i
  constructor
  · intro h
    have e:=((Finset.mem_filter.mp h).2 :
      (rechart D R).restriction i=l.comp R.toLinearMap.toAddMonoidHom)
    rw [rechart_restriction] at e
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    apply AddMonoidHom.ext
    intro u
    obtain ⟨v,rfl⟩:=R.surjective u
    exact DFunLike.congr_fun e v
  · intro h
    have e:=((Finset.mem_filter.mp h).2 : D.restriction i=l)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [rechart_restriction,e]

theorem rechart_nConst (R:Word 2≃ₗ[F] Word 2):(rechart D R).nConst=D.nConst := by
  unfold nConst
  have g:=rechart_group D R (0:Word 2→+F)
  have e:(0:Word 2→+F).comp R.toLinearMap.toAddMonoidHom=0:=by
    ext x; rfl
  rw [e] at g
  exact congrArg Finset.card g

theorem rechart_qBase (R:Word 2≃ₗ[F] Word 2) (x:Word 6):
    (rechart D R).qBase x=D.qBase x := by
  unfold qBase
  change halfBit ((rechart D R).word x 0).val=halfBit (D.word x 0).val
  rw [rechart_word,R.map_zero]

theorem rechart_mass (R:Word 2≃ₗ[F] Word 2) (x:Word 6):
    (rechart D R).layerMass x=D.layerMass x := by
  unfold layerMass
  simp only [show ∀ u,(rechart D R).ht x u=D.ht x (R u) from fun _=>rfl]
  exact Equiv.sum_comp R.toEquiv (fun u=>D.ht x u)

theorem rechart_sizes (R:Word 2≃ₗ[F] Word 2) (e:Equiv.Perm (Fin 3))
    (r:∀ g u,dot (threeDirections (e g)) (R u)=dot (threeDirections g) u) (g:Fin 3):
    (rechart D R).group (dotHom (threeDirections g))=D.group (dotHom (threeDirections (e g))) := by
  rw [←rechart_group D R (dotHom (threeDirections (e g)))]
  congr 1
  apply AddMonoidHom.ext
  intro u
  change dot u (threeDirections g)=dot (R u) (threeDirections (e g))
  rw [dot_comm u,dot_comm (R u)]
  exact (r g u).symm

def rechart_model {v:Word 6→ℤ} (M:MassModel D v) (R:Word 2≃ₗ[F] Word 2):
    MassModel (rechart D R) v :=
  ⟨M.coord,fun x ne=>(rechart_mass D R (M.coord x)).trans (M.off x ne)⟩

theorem rechart_half (R:Word 2≃ₗ[F] Word 2) (a b:Word 2)
    (eq:∀ u,dot a (R u)=dot b u) (x:Word 6) :
    (rechart D R).halfMass x b=D.halfMass x a := by
  unfold halfMass
  simp only [show ∀ u,(rechart D R).ht x u=D.ht x (R u) from fun _=>rfl,←eq]
  exact Equiv.sum_comp R.toEquiv (fun u=>if dot a u=1 then D.ht x u else 0)

def rechart_fit {v:Word 6→ℤ} (M:MassModel D v) (R:Word 2≃ₗ[F] Word 2)
    (perm:Equiv.Perm (Fin 3)) (eq:∀ g u,dot (threeDirections (perm g)) (R u)=dot (threeDirections g) u)
    {S:(Word 5×F)≃ₗ[F] Word 6} {e:F} (g:Fin 3)
    (T:Fit M S e (threeDirections (perm g))) :
    Fit (rechart_model D M R) S e (threeDirections g) := by
  let a:=threeDirections (perm g)
  let b:=threeDirections g
  let D':=rechart D R
  have h (x:Word 6):D'.halfMass x b=D.halfMass x a:=rechart_half D R a b (eq g) x
  have l (x:Word 6):D'.loss x b=D.loss x a:=by
    unfold loss
    rw [h,rechart_mass]
  have n:D'.group (dotHom b)=D.group (dotHom a):=rechart_sizes D R perm eq g
  have c (x:Word 6):(rechart_model D M R).coord x=M.coord x:=rfl
  refine ⟨T.coeff,T.half,?_,?_,T.nonnegative,?_,T.even_coeff,?_,?_,?_⟩
  · rw [c,h]; exact T.half_zero
  · intro x; rw [c,h]; exact T.orient x
  · intro x ne; rw [c,l]; exact T.loss_eq x ne
  · intro x; rw [c,h]; exact T.odd_coeff x
  · intro p
    dsimp only
    rw [n]
    exact T.walsh p
  · intro H inj p
    dsimp only
    rw [n]
    exact T.restricted H inj p

end Binary57.LocalPrices
