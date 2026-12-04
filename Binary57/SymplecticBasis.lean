import Binary57.SymplecticSplit
namespace Binary57.Symplectic
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

def twoHead {n} : Word (n+2) ≃ₗ[F] ((F×F)×Word n) where
  toFun x := ((x 0,x 1),fun i => x i.succ.succ)
  invFun x := Fin.cons x.1.1 (Fin.cons x.1.2 x.2)
  left_inv x := by funext i; refine Fin.cases ?_ (fun j => ?_) i
                   · rfl
                   · refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  right_inv x := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def stdPair : (k r : ℕ) → Word (r+2*k) → Word (r+2*k) → F
  | 0,_,_,_ => 0
  | k+1,r,x,y => (twoHead x).1.1*(twoHead y).1.2+(twoHead x).1.2*(twoHead y).1.1+
      stdPair k r (twoHead x).2 (twoHead y).2

def trimRad : (k r : ℕ) → Word (r+2*k) ≃ₗ[F] (Word (0+2*k)×Word r)
  | 0,r => {
      toFun := fun x => (0,x)
      invFun := fun x => x.2
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext (funext (fun i => Fin.elim0 i)) rfl
      map_add' := fun x y => by simp
      map_smul' := fun s x => Prod.ext (funext (fun i => Fin.elim0 i)) rfl }
  | k+1,r =>
    twoHead.trans (((LinearEquiv.refl F (F×F)).prodCongr (trimRad k r)).trans
      ((LinearEquiv.prodAssoc F (F×F) (Word (0+2*k)) (Word r)).symm.trans
      (twoHead.symm.prodCongr (LinearEquiv.refl F (Word r)))))

theorem trim_standard (k r) (x y : Word (r+2*k)) :
    stdPair k 0 (trimRad k r x).1 (trimRad k r y).1=stdPair k r x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change _+_+stdPair k 0 (trimRad k r (twoHead x).2).1 (trimRad k r (twoHead y).2).1=
      _+_+stdPair k r (twoHead x).2 (twoHead y).2
    rw [ih]; rfl

universe u
theorem standard_exists (k : ℕ) : ∀ (V : Type u) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : DualPair V) (alt : ∀ v,B v v=0) (sym : ∀ x y,B x y=B y x) (inj : Function.Injective B)
    (_ : Module.finrank F V=2*k), ∃ e : Word (0+2*k) ≃ₗ[F] V,
      ∀ x y,B (e x) (e y)=stdPair k 0 x y := by
  induction k with
  | zero =>
    intro V _ _ _ B alt sym inj dim
    have dz : Module.finrank F V=0 := by simpa using dim
    letI : Subsingleton V := Module.finrank_zero_iff.mp dz
    obtain ⟨e⟩ : Nonempty (Word (0+2*0) ≃ₗ[F] V) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (by rw [Module.finrank_fin_fun,dz])
    exact ⟨e,fun x y => (Subsingleton.elim (e x) 0) ▸ (by simp [stdPair])⟩
  | succ k ih =>
    intro V _ _ _ B alt sym inj dim
    obtain ⟨p⟩ := choose_pair B inj (by omega)
    have de := (p.split alt sym).finrank_eq
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self] at de
    obtain ⟨e,eq⟩ := ih p.proj.ker (restrictPair B p.proj.ker) (fun x => alt x.val) (fun x y => sym x.val y.val)
      (p.nondegenerate alt sym inj) (by omega)
    let iso := twoHead.trans (((LinearEquiv.refl F (F×F)).prodCongr e).trans (p.split alt sym))
    refine ⟨iso,fun x y => ?_⟩
    change B (p.split alt sym (_,e (twoHead x).2)) (p.split alt sym (_,e (twoHead y).2))=_
    rw [p.standard alt sym,eq]; rfl
end Binary57.Symplectic
