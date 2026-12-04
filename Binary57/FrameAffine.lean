import Binary57.FrameSums
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (constDeg addDeg translateDeg)
open scoped BigOperators Classical
set_option maxRecDepth 4096
namespace FiveFrame
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

 
theorem affine_vanish {g : Word 4 → F} (d : degreeLE 1 g)
    (van : ∀ i,g (A.pt i).val=0) (x : Word 4) : g x=0 := by
  obtain ⟨l,rep⟩ := Binary60.affine_character d
  let t := dotHom l
  have agree (i : Fin 5) : t (A.pt i).val = -g 0 := by
    have h := rep (A.pt i).val
    rw [van] at h; change dot _ l=_; linear_combination -h
  have e := map_sum t (fun i : Fin 5 => (A.pt i).val) Finset.univ
  rw [A.points_sum,map_zero] at e
  simp_rw [agree] at e
  have ch : ∀ b : F,(∑ _i : Fin 5,-b)=b := by decide
  rw [ch] at e
  rcases A.shape x with ⟨rfl,_⟩|⟨i,rfl,_⟩|⟨i,j,_,rfl,_⟩
  · exact e.symm
  · exact van i
  · rw [rep]; change t (_+_)+g 0=0
    rw [map_add,agree,agree,←e]; simp

def shiftMap (v : Fin 5 → Word 4) : Word 4 →ₗ[F] Word 4 where
  toFun z := ∑ i,A.eval z i • v i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t a := by simp [Finset.smul_sum,smul_smul]

def liftAt (v : Fin 5 → Word 4) (z u : Word 4) : C :=
  D.word z ((A.shiftMap v z + ∑ i,v i)+u)

theorem lift_point (v : Fin 5 → Word 4) (i : Fin 5) (u : Word 4) :
    A.liftAt v (A.pt i).val u=D.word (A.pt i).val (v i+u) := by
  have h : (∑ j : Fin 5,face i j • v j)+(∑ j : Fin 5,v j)=v i := by
    rw [← Finset.sum_add_distrib]
    have each (j : Fin 5) : face i j • v j+v j=if j=i then v i else 0 := by
      by_cases e : j=i
      · simp [e,face]
      · simp [face,e,Ne.symm e,add_eq_zero_iff_eq]
    simp_rw [each]; simp
  unfold liftAt shiftMap; simp only [LinearMap.coe_mk,AddHom.coe_mk,A.at_point,h]

def affineLinear (v : Fin 5 → Word 4) : Word 4 →ₗ[F] C :=
  D.coords.toLinearMap.comp ((LinearMap.id (R:=F) (M:=Word 4)).prod (A.shiftMap v))

theorem linear_translate (v : Fin 5 → Word 4) (z u : Word 4) :
    A.liftAt v z u=A.affineLinear v z + D.rootL ((∑ i,v i)+u) := by
  change D.coords (z,_) = D.coords (z,A.shiftMap v z)+D.coords (0,_)
  rw [← map_add]; simp [Prod.mk_add_mk,add_assoc]

theorem lift_root_add (v : Fin 5 → Word 4) (z u t : Word 4) :
    A.liftAt v z (u+t)=A.liftAt v z u+D.rootL t := by
  simp only [A.linear_translate,map_add,add_assoc]

theorem radical_difference_deg {n} {E : BinaryCode n} (ev : ∀ x : E,2∣wt x.val) {u : E} (hr : u∈radical E) :
    degreeLE 2 (diff u (fun x : E => heightParity x.val)) := by
  intro a b c x
  have h := fourth_polarization ev u a b c x
  have zero (v : E) : dot u.val v.val=0 := (dot_comm _ _).trans (hr v)
  simpa only [zero,zero_mul,zero_add] using h

theorem restrict_degree {n} {g : C → F} (d : degreeLE n g) (v : Fin 5 → Word 4) (u : Word 4) :
    degreeLE n (fun z => g (A.liftAt v z u)) := by
  simp_rw [A.linear_translate]
  exact degree_precomp n (A.affineLinear v).toAddMonoidHom _ (translateDeg n _ d)

theorem affine_slices (ev : ∀ x : C,2∣wt x.val) (v : Fin 5 → Word 4)
    (base : Word 4 → F) (atFive : ∀ i u,heightParity (A.liftAt v (A.pt i).val u).val=base u)
    (z : Word 4) :
    degreeLE 1 (fun u => heightParity (A.liftAt v z u).val-base u) := by
  intro a b u
  let f := fun x : C => heightParity x.val
  let G := diff (D.rootL b) (diff (D.rootL a) f)
  have d : degreeLE 1 G := radical_difference_deg ev (D.root a) (D.rootL b)
  let g := fun x : Word 4 => G (A.liftAt v x u)-diff b (diff a base) u
  have gd : degreeLE 1 g := by
    simpa only [g,sub_eq_add_neg] using addDeg 1 (A.restrict_degree d v u) (constDeg (G:=Word 4) 1 (-diff b (diff a base) u))
  have eq (x : Word 4) : diff b (diff a (fun y => heightParity (A.liftAt v x y).val-base y)) u=g x := by
    dsimp only [g,G,f,diff]
    simp_rw [A.lift_root_add]
    ring
  rw [eq]; apply A.affine_vanish gd _ z
  intro i; rw [←eq]; simp [atFive,diff]

end FiveFrame
end Binary57
