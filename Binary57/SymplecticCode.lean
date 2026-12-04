import Binary57.SymplecticBasis
import Binary57.FrameTransfer
import Binary57.LayerComparison
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem alternating {n} {C : BinaryCode n} (ev : ∀ x : C,2∣wt x.val) (x : C) : dot x.val x.val=0 := by
  unfold dot; rw [←overlap_mod]
  have e : overlap x.val x.val=wt x.val := by
    simp only [overlap,wt,norm_eq_sum]; exact Finset.sum_congr rfl (fun i _ =>
      (by decide : ∀ a : F,(a*a).val=a.val) _)
  rw [e]; exact (ZMod.natCast_eq_zero_iff _ 2).mpr (ev _)

theorem split_word {n q r} {C : BinaryCode n} (D : Chart C q r) (z : Word q) (u : Word r) :
    D.word z u=D.sectionL z+D.rootL u := by
  change D.coords (z,u)=D.coords (z,0)+D.coords (0,u)
  rw [←map_add]; simp

theorem quotient_dot {n q r} {C : BinaryCode n} (D : Chart C q r) (z t : Word q) (u v : Word r) :
    dot (D.word z u).val (D.word t v).val=D.quotientPair t z := by
  have root (y : C) (s : Word r) : dot y.val (D.rootL s).val=0 := D.root s y
  rw [split_word D z u,split_word D t v,Submodule.coe_add,Submodule.coe_add,
    dot_add_left,dot_add_right,dot_add_right,root,root,add_zero,add_zero,dot_comm (D.rootL u).val,root,add_zero]
  rfl

theorem coordinates_of_rank {n k r} {C : BinaryCode n} (hk : rank C=r+2*k)
    (ev : ∀ x : C,2∣wt x.val) (hr : Module.finrank F (radical C)=r) :
    ∃ e : Word (r+2*k) ≃ₗ[F] C,∀ x y,dot (e x).val (e y).val=stdPair k r x y := by
  obtain ⟨D⟩ := exists_chart (q:=0+2*k) hk hr (by omega)
  obtain ⟨e,form⟩ := standard_exists k _ D.quotientPair
    (fun x => alternating ev (D.sectionL x)) (fun x y => dot_comm _ _) (D.quotientPair_inj hr)
    (by rw [Module.finrank_fin_fun]; omega)
  let iso := (trimRad k r).trans ((e.prodCongr (LinearEquiv.refl F (Word r))).trans D.coords)
  refine ⟨iso,fun x y => ?_⟩
  change dot (D.word (e (trimRad k r x).1) _).val (D.word (e (trimRad k r y).1) _).val=_
  rw [dot_comm,quotient_dot,form,trim_standard]

def tripleBit : F×F →ₗ[F] Word 3 where
  toFun x := ![x.1,x.2,x.1+x.2]
  map_add' a b := by ext i; fin_cases i <;> simp [add_assoc,add_left_comm,add_comm]
  map_smul' s a := by ext i; fin_cases i <;> simp [mul_add]

def model : (k r : ℕ) → Word (r+2*k) →ₗ[F] Word (3*k)
  | 0,_ => 0
  | k+1,r => (joinL ((model k r).comp (LinearMap.snd F (F×F) _))
      (tripleBit.comp (LinearMap.fst F _ _))).comp twoHead.toLinearMap

theorem dot_join {X : Type*} [AddCommMonoid X] [Module F X] {n m}
    (l : X →ₗ[F] Word n) (q : X →ₗ[F] Word m) (x y : X) :
    dot (joinL l q x) (joinL l q y)=dot (l x) (l y)+dot (q x) (q y) := by
  simp only [dot,Fin.sum_univ_add]; simp [joinL]

theorem model_dot (k r) (x y : Word (r+2*k)) :
    dot (model k r x) (model k r y)=stdPair k r x y := by
  induction k with
  | zero => simp [model,stdPair,dot]
  | succ k ih =>
    change dot (joinL _ _ (twoHead x)) (joinL _ _ (twoHead y))=_
    rw [dot_join]; change dot (model k r _) (model k r _)+dot (tripleBit _) (tripleBit _)=_
    rw [ih,show ∀ a b : F×F,dot (tripleBit a) (tripleBit b)=a.1*b.2+a.2*b.1 by decide]
    exact add_comm _ _

theorem even_model (k r) (x : Word (r+2*k)) : 2∣wt (model k r x) := by
  induction k with
  | zero => simp [model,wt]
  | succ k ih =>
    change 2∣wt (joinL _ _ (twoHead x)); rw [join_weight]
    exact dvd_add (ih _) ((by decide : ∀ a : F×F,2∣wt (tripleBit a)) _)

end Binary57.Symplectic
