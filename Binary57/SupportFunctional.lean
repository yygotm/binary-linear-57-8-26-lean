import Binary57.HeightLayers
import Binary57.RootGood
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic Symplectic
open Binary60.Low (mulDeg card_supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def supportEval {n} {C:BinaryCode n} (e : M ≃ₗ[F] C) (c:C) (u:M) : F :=
  heightParity (e u).val * dot (e u).val c.val

theorem supportEval_even {n} {C:BinaryCode n} (e : M ≃ₗ[F] C) (ev : ∀ x:C,2∣wt x.val) (c d:C) :
    2∣mass (supportEval e c) ∧ 2∣mass (fun u => supportEval e c u*supportEval e d u) := by
  let f (u:M) := heightParity (e u).val
  let l (x:C) := (polarMap C x).comp e.toLinearMap
  have four : degreeLE 4 f := by
    change degreeLE 4 ((fun x:C => heightParity x.val) ∘ e.toLinearMap.toAddMonoidHom)
    exact degree_precomp 4 _ _ (height_degree ev)
  have lin (x:C) : degreeLE 1 (fun u => l x u) := by intro a b u; simp [diff,map_add]
  have even {k} {g:M → F} (dg : degreeLE k g) (lt:k<8) : 2∣mass g := by
    have h := support_even dg lt; rwa [card_supp] at h
  have eq (u:M) : supportEval e c u*supportEval e d u=f u*(l c u)*(l d u) :=
    (by decide : ∀ a b v:F,(a*b)*(a*v)=a*b*v) _ _ _
  constructor
  · exact even (mulDeg 4 1 four (lin c)) (by decide)
  · simp_rw [eq]; exact even (mulDeg 5 1 (mulDeg 4 1 four (lin c)) (lin d)) (by decide)

def evalHalf {n} {C:BinaryCode n} (e : M ≃ₗ[F] C) (ev : ∀ x:C,2∣wt x.val) : C →ₗ[F] F where
  toFun x := ((mass (supportEval e x)/2:ℕ):F)
  map_add' x y := by
    have h := mass_xor (supportEval e x) (supportEval e y)
    have eq : (fun u => supportEval e x u+supportEval e y u)=supportEval e (x+y) := by
      funext u; simp only [supportEval,Submodule.coe_add,dot_add_right,mul_add]
    rw [eq] at h
    obtain ⟨a,ha⟩ := (supportEval_even e ev x y).1
    obtain ⟨b,hb⟩ := (supportEval_even e ev y x).1
    obtain ⟨v,hv⟩ := (supportEval_even e ev x y).2
    rw [←Nat.cast_add,ZMod.natCast_eq_natCast_iff]; change _ % 2 = _ % 2; omega
  map_smul' t x := by
    rcases Binary60.Low.bitCases t with a|a
    · subst t; simp [supportEval,mass,dot]
    · subst t; simp

theorem support_vector {C:BinaryCode 57} (e : M ≃ₗ[F] C) (ev : ∀ x:C,2∣wt x.val)
    (hr : Module.finrank F (radical C)=0) :
    ∃ h:C,∀ x:C,dot x.val h.val=((mass (supportEval e x)/2:ℕ):F) := by
  have inrange : evalHalf e ev∈(polarMap C).range := by
    rw [polar_range]; apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx; rw [Submodule.finrank_eq_zero.mp hr] at hx
    rw [show x=0 from hx,map_zero]
  obtain ⟨h,eq⟩ := inrange
  exact ⟨h,fun x => DFunLike.congr_fun eq x⟩

theorem support_mod_four {C:BinaryCode 57} (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val)
    (hr : Module.finrank F (radical C)=0) (e : M ≃ₗ[F] C) :
    mass (fun x => heightParity (e x).val)%4=2 := by
  obtain ⟨j,eq⟩ := coordinates_of_rank (k:=4) (r:=0) hk ev hr
  have t := (support_model C 4 0 j (model 4 0) ev (even_model 4 0)
    (fun x y => (eq x y).trans (model_dot 4 0 x y).symm) model_weight8 (by decide) rfl).1
  have mass_eq (i:M ≃ₗ[F] C) : mass (fun x => heightParity (i x).val)=mass (fun y:C => heightParity y.val) :=
    i.toEquiv.sum_comp (fun y:C => (heightParity y.val).val)
  exact (congrArg (fun u:ℕ => u%4) ((mass_eq e).trans (mass_eq j).symm)).trans t

end Binary57.Marks
