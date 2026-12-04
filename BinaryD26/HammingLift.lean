import BinaryD26.HammingSeven
import BinaryD26.OddMoments

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

def parityLin {n : ℕ} : Word n →ₗ[F] F where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

theorem parityLin_eq {n : ℕ} (x : Word n) : parityLin x = (wt x : F) := parityWeight x

private theorem choose_away {α : Type*} [Fintype α] (s : Finset α)
    (lt : s.card < Fintype.card α) : ∃ x : α, x ∉ s := by
  by_contra! h
  have e : s = Finset.univ := by ext x; simp [h x]
  rw [e, Finset.card_univ] at lt
  omega

 
theorem hamming_map_ones_zero {H : BinaryCode 7} (hr : rank H = 4)
    (hd : HasMinDistanceAtLeast H 3) (j : H) (hj : j.val = 1) (f : H →ₗ[F] Word 3)
    (noKer3 : ∀ x : H, wt x.val = 3 → f x ≠ 0)
    (oneKer4 : ∀ x y : H, wt x.val = 4 → wt y.val = 4 → f x = 0 → f y = 0 → x = y)
    (noOddFiber3 : ∀ x y : H, wt x.val = 3 → wt y.val = 3 →
      f x = f y → parityLin (f x) ≠ 0 → x = y) : f j = 0 := by
  by_contra hjf
  let p := (parityLin (n := 7)).comp H.subtype
  let E := p.ker
  have pj : p j = 1 := by
    change parityLin j.val = 1
    rw [parityLin_eq, hj, weight_ones]
    decide
  have pn : p ≠ 0 := by intro he; rw [he] at pj; simp at pj
  have Ep := Module.Dual.finrank_ker_add_one_of_ne_zero pn
  change Module.finrank F E + 1 = rank H at Ep
  have eDim : Module.finrank F E = 3 := by omega
  have eCard : Fintype.card E = 8 := by
    rw [Module.card_eq_pow_finrank (K := F), eDim, ZMod.card]
    decide
  have even_weight {x : H} (hx : x ≠ 0) (hp : p x = 0) : wt x.val = 4 := by
    have hs := hamming7_weights hd j hj x
    change parityLin x.val = 0 at hp
    have he := (ZMod.natCast_eq_zero_iff _ _).mp ((parityLin_eq x.val).symm.trans hp)
    change 2 ∣ wt x.val at he
    have hn : wt x.val ≠ 0 := fun hz => hx (Subtype.ext (hammingNorm_eq_zero.mp hz))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  have pKer (x : H) (h : f x = 0) : p x = 0 := by
    have hs := hamming7_weights hd j hj x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hw | hw | hw | hw
    · change parityLin x.val = 0
      rw [parityLin_eq, hw]
      decide
    · exact (noKer3 x hw h).elim
    · change parityLin x.val = 0
      rw [parityLin_eq, hw]
      decide
    · have ei : x = j := Subtype.ext ((full_weight_eq_ones hw).trans hj.symm)
      exact (hjf (ei ▸ h)).elim
  have findKer : ∃ e : H, e ≠ 0 ∧ f e = 0 := by
    by_contra! h
    have inj : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun m hm => by
      by_contra hn
      exact h m hn hm))
    have he := LinearMap.finrank_range_of_inj inj
    have hh := Submodule.finrank_le f.range
    rw [Module.finrank_fin_fun] at hh
    change _ = rank H at he
    omega
  obtain ⟨e, en, ef⟩ := findKer
  let eE : E := ⟨e, pKer e ef⟩
  have zker : f.ker = Submodule.span F {e} := by
    apply le_antisymm
    · intro x hx
      by_cases h0 : x = 0
      · simp [h0]
      change f x = 0 at hx
      have eq := oneKer4 x e (even_weight h0 (pKer x hx)) (even_weight en (pKer e ef)) hx ef
      rw [eq]
      exact Submodule.mem_span_singleton_self e
    · apply Submodule.span_le.mpr
      simpa using ef
  have fDim := f.finrank_range_add_finrank_ker
  rw [zker, finrank_span_singleton en] at fDim
  change Module.finrank F f.range + 1 = rank H at fDim
  have fonto : Function.Surjective f := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  have zero_output (u : E) (hu0 : u.val ≠ 0) (hue : u.val ≠ e) :
      parityLin (f (j+u.val)) = 0 := by
    have second : u.val+e ≠ 0 := by
      intro h
      apply hue
      have tt : ∀ a b : F, a+b=0 → a=b := by decide
      apply Subtype.ext
      funext i
      exact tt _ _ (congrFun (congrArg Subtype.val h) i)
    have he₁ := even_weight hu0 u.property
    have hpu : p (u.val+e) = 0 := by
      rw [map_add, show p u.val = 0 from u.property, pKer e ef, zero_add]
    have he₂ := even_weight second hpu
    have hw₁ : wt (j+u.val).val = 3 := by
      change wt (j.val+u.val.val) = 3
      rw [hj, add_comm]
      have h := wt_add_ones u.val.val
      omega
    have hw₂ : wt (j+(u.val+e)).val = 3 := by
      change wt (j.val+(u.val+e).val) = 3
      rw [hj, add_comm]
      have h := wt_add_ones (u.val+e).val
      omega
    by_contra odd
    have heq : f (j+u.val) = f (j+(u.val+e)) := by rw [← add_assoc, map_add f (j+u.val) e, ef, add_zero]
    have eq := noOddFiber3 _ _ hw₁ hw₂ heq odd
    have eq₁ := add_left_cancel eq
    have eq₂ := add_left_cancel (show u.val + 0 = u.val + e by simpa using eq₁)
    exact en eq₂.symm
  obtain ⟨u, hu⟩ := choose_away ({0,eE} : Finset E) (by
    have h := Finset.card_insert_le (0 : E) {eE}
    rw [eCard]
    simp at h
    omega)
  obtain ⟨v, hv⟩ := choose_away ({0,eE,u,u+eE} : Finset E) (by
    have h₁ := Finset.card_insert_le (0 : E) {eE,u,u+eE}
    have h₂ := Finset.card_insert_le eE {u,u+eE}
    have h₃ := Finset.card_insert_le u {u+eE}
    rw [eCard]
    simp only [Finset.card_singleton] at h₃
    omega)
  have hu0 : u.val ≠ 0 := fun h => hu (by simp [show u=0 from Subtype.ext h])
  have hue : u.val ≠ e := fun h => hu (by simp [show u=eE from Subtype.ext h])
  have hv0 : v.val ≠ 0 := fun h => hv (by simp [show v=0 from Subtype.ext h])
  have hve : v.val ≠ e := fun h => hv (by simp [show v=eE from Subtype.ext h])
  have add_cancel (a b c : H) (h : a+b=c) : b=a+c := by
    apply Subtype.ext
    funext i
    have bit : ∀ a b c : F, a+b=c → b=a+c := by decide
    exact bit _ _ _ (congrFun (congrArg Subtype.val h) i)
  have huv0 : (u+v : E).val ≠ 0 := by
    intro h
    change u.val + v.val = 0 at h
    have e' := add_cancel _ _ _ h
    rw [add_zero] at e'
    exact hv (by simp [show v=u from Subtype.ext e'])
  have huve : (u+v : E).val ≠ e := by
    intro h
    exact hv (by simp [show v=u+eE from Subtype.ext (add_cancel _ _ _ h)])
  let Q := (parityLin (n := 3)).comp f
  have q₁ : Q (j+u.val) = 0 := zero_output u hu0 hue
  have q₂ : Q (j+v.val) = 0 := zero_output v hv0 hve
  have q₃ : Q (j+(u+v : E).val) = 0 := zero_output (u+v) huv0 huve
  change Q (j+(u.val+v.val)) = 0 at q₃
  simp only [map_add] at q₁ q₂ q₃
  have qj : Q j = 0 := by
    have bit : ∀ a b c : F, a+b=0 → a+c=0 → a+(b+c)=0 → a=0 := by decide
    exact bit _ _ _ q₁ q₂ q₃
  have qe : Q e = 0 := by simp [Q, ef]
  have qE (z : E) : Q z.val = 0 := by
    by_cases hz : z.val = 0
    · simp [hz]
    by_cases hze : z.val = e
    · rw [hze, qe]
    have h := zero_output z hz hze
    change Q (j+z.val) = 0 at h
    rw [map_add, qj, zero_add] at h
    exact h
  obtain ⟨z, hz⟩ := fonto (Pi.single (0 : Fin 3) (1 : F))
  have zq : Q z = 1 := by
    change parityLin (f z) = 1
    rw [hz, parityLin_eq, single_weight]
    simp
  have casesZ : p z = 0 ∨ p z = 1 := by exact (by decide : ∀ t : F, t=0 ∨ t=1) _
  rcases casesZ with h | h
  · have nz := qE ⟨z,h⟩
    rw [zq] at nz
    exact one_ne_zero nz
  · have hzj : p (z+j) = 0 := by rw [map_add, h, pj]; decide
    have q := qE ⟨z+j,hzj⟩
    change Q (z+j) = 0 at q
    rw [map_add, zq, qj, add_zero] at q
    exact one_ne_zero q

end BinaryD26
