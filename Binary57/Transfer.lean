import Binary57.Geometry
import Binary60.Unconditional

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators

noncomputable def coordinates (C : BinaryCode 57) (hk : rank C = 8) : M ≃ₗ[F] C :=
  (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
    rw [Module.finrank_fin_fun]; exact hk.symm)).some

def half {C : BinaryCode 57} (e : M ≃ₗ[F] C) (x : M) : F :=
  ((hammingNorm (e x).val / 2 : ℕ) : F)

theorem half_degree {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) : degreeLE 2 (half e) :=
  degree_precomp (G:=M) (H:=C) 2 e.toLinearMap.toAddMonoidHom
    (fun y : C => ((hammingNorm y.val / 2 : ℕ) : F)) (halfWeight_degree C ev)

noncomputable def codeForm {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) : Form where
  q := half e
  B := polarMap (half_degree e ev)
  zero := by simp [half]
  law := hasPolar_of_degree (half_degree e ev)

 

theorem code_polar {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) (x y : M) :
    dot x ((codeForm e ev).B y) = (overlap (e x).val (e y).val : F) := by
  let Q := codeForm e ev
  have h := Q.law x y
  rw [Q.zero,add_zero] at h
  have w := weight_add (e x).val (e y).val
  have a := ev (e x); have b := ev (e y); have c := ev (e (x+y))
  rw [map_add,Submodule.coe_add] at c
  have nh : hammingNorm ((e x).val+(e y).val)/2 + overlap (e x).val (e y).val =
      hammingNorm (e x).val/2 + hammingNorm (e y).val/2 := by omega
  have cast := congrArg (fun n : ℕ => (n:F)) nh
  change half e (x+y) = half e x + half e y + dot x (Q.B y) at h
  simp only [half,map_add,Submodule.coe_add] at h
  simp only [Nat.cast_add] at cast
  change dot x (Q.B y) = _
  exact (by decide : ∀ u v w l o : F, u=v+w+l → u+o=v+w → l=o) _ _ _ _ _ h cast

private theorem weight_pos {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (hd : HasMinDistanceAtLeast C 26) {x : M} (hx : x≠0) : 26 ≤ hammingNorm (e x).val :=
  hd _ (e x).property (fun h => hx (e.map_eq_zero_iff.mp (Subtype.ext h)))

private theorem weight_singular {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    {x : M} (hx : x≠0) (h : half e x=0) : 28 ≤ hammingNorm (e x).val := by
  have a := weight_pos e hd hx
  have b := ev (e x)
  have z := congrArg ZMod.val h
  change (((hammingNorm (e x).val/2 : ℕ) : ZMod 2)).val = (0 : ZMod 2).val at z
  rw [ZMod.val_natCast,ZMod.val_zero] at z
  omega

private def consL {n : ℕ} (l : M →ₗ[F] F) (f : M →ₗ[F] Word n) : M →ₗ[F] Word (n+1) where
  toFun x := Fin.cons (l x) (f x)
  map_add' x y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' r x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem cons_weight {n : ℕ} (l : M →ₗ[F] F) (f : M →ₗ[F] Word n) (x : M) :
    hammingNorm (consL l f x) = (l x).val + hammingNorm (f x) := by
  rw [norm_eq_sum,Fin.sum_univ_succ,norm_eq_sum]; rfl

 
theorem no_singular_six {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (U : Submodule F M) (hu : Module.finrank F U=6)
    (hs : (codeForm e ev).Singular U) : False := by
  have d := U.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun,hu] at d
  obtain ⟨a⟩ : Nonempty ((M ⧸ U) ≃ₗ[F] Word 2) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  let t := a.toLinearMap.comp U.mkQ
  let u := (LinearMap.proj (R:=F) (φ:=fun _ : Fin 2 => F) 0).comp t
  let v := (LinearMap.proj (R:=F) (φ:=fun _ : Fin 2 => F) 1).comp t
  let base := C.subtype.comp e.toLinearMap
  let f := consL u (consL v (consL (u+v) base))
  have low (x : M) (hx : x≠0) : 28 ≤ hammingNorm (f x) := by
    change 28 ≤ hammingNorm (consL _ _ _)
    simp only [cons_weight,LinearMap.add_apply]
    change 28 ≤ (u x).val + ((v x).val + ((u x + v x).val + hammingNorm (e x).val))
    by_cases h : x ∈ U
    · have := weight_singular e hd ev hx (hs x h); omega
    · have ht : t x ≠ 0 := by
        intro hz
        apply h
        exact (Submodule.Quotient.mk_eq_zero U).mp (a.map_eq_zero_iff.mp hz)
      have bits : u x≠0 ∨ v x≠0 := by
        by_contra! hz
        apply ht
        funext i; fin_cases i
        · exact hz.1
        · exact hz.2
      have extra := (by decide : ∀ a b : F, a≠0 ∨ b≠0 →
        a.val+(b.val+(a+b).val)=2) (u x) (v x) bits
      have := weight_pos e hd hx
      omega
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have h := low x hn
    rw [hx,hammingNorm_zero] at h
    omega
  apply Binary60.noCode60_unconditional
  refine ⟨f.range,(LinearMap.finrank_range_of_inj hi).trans (Module.finrank_fin_fun F),?_⟩
  rintro _ ⟨x,rfl⟩ hn
  exact low x (fun h => hn (h ▸ map_zero f))

theorem singular_dimension {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (U : Submodule F M) (hs : (codeForm e ev).Singular U) : Module.finrank F U ≤ 5 := by
  let f := (C.subtype.comp e.toLinearMap).comp U.subtype
  have hi : Function.Injective f := C.subtype_injective.comp (e.injective.comp U.subtype_injective)
  have hr := LinearMap.finrank_range_of_inj hi
  have dist : HasMinDistanceAtLeast f.range 28 := by
    rintro _ ⟨x,rfl⟩ hn
    exact weight_singular e hd ev (fun h => hn ((show x=0 from Subtype.ext h) ▸ map_zero f)) (hs x x.property)
  have le := U.finrank_le
  rw [Module.finrank_fin_fun] at le
  by_contra! h
  rcases (by omega : Module.finrank F U=6 ∨ Module.finrank F U=7 ∨ Module.finrank F U=8) with h6|h7|h8
  · exact no_singular_six e hd ev U h6 hs
  · exact Binary58.noCode58 (Binary60.pad_to (N:=58) f.range (hr.trans h7) dist (by decide))
  · have g0 := griesmer f.range 28 dist
    rw [hr,h8] at g0
    have le' := effective_le f.range
    have num : g 8 28 = 58 := by decide
    omega

end Binary57
