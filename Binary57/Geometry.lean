import CodeArithmetic.Quadratic
import Mathlib.LinearAlgebra.Projection

namespace Binary57
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
abbrev M := Word 8

 

structure Form where
  q : M → F
  B : M →ₗ[F] M
  zero : q 0 = 0
  law : HasPolar q B

namespace Form
abbrev rad (Q : Form) := Q.B.ker
noncomputable abbrev rdim (Q : Form) := Module.finrank F Q.rad
noncomputable def zeros (Q : Form) := Finset.univ.filter (fun x => Q.q x = 0)
noncomputable def delta (Q : Form) := Q.zeros.card
def Singular (Q : Form) (U : Submodule F M) := ∀ x ∈ U, Q.q x = 0

theorem add_rad (Q : Form) (x : M) (a : Q.rad) : Q.q (x+a.val) = Q.q x + Q.q a.val := by
  rw [Q.law,Q.zero,show Q.B a.val = 0 from a.property]
  simp [dot]

noncomputable def onRad (Q : Form) : Q.rad →ₗ[F] F where
  toFun a := Q.q a.val
  map_add' a b := Q.add_rad a.val b
  map_smul' s a := by
    rcases (by decide : ∀ z : F, z=0 ∨ z=1) s with rfl|rfl <;> simp [Q.zero]

noncomputable def singularRad (Q : Form) : Submodule F M :=
  Q.onRad.ker.map Q.rad.subtype

theorem singularRad_le (Q : Form) : Q.singularRad ≤ Q.rad := by
  rintro x ⟨y,_,rfl⟩; exact y.property

theorem singularRad_q (Q : Form) : Q.Singular Q.singularRad := by
  rintro x ⟨y,hy,rfl⟩; exact hy

theorem singularRad_dim (Q : Form) :
    Module.finrank F Q.singularRad + Module.finrank F Q.onRad.range = Q.rdim := by
  have e := (Submodule.equivMapOfInjective Q.rad.subtype Q.rad.subtype_injective Q.onRad.ker).finrank_eq
  have h := Q.onRad.finrank_range_add_finrank_ker
  change Module.finrank F Q.onRad.ker = Module.finrank F Q.singularRad at e
  change _ + _ = Module.finrank F Q.rad
  omega

theorem rad_singular (Q : Form) (h : Q.onRad = 0) : Q.Singular Q.rad := by
  intro x hx
  exact DFunLike.congr_fun h (⟨x,hx⟩ : Q.rad)

theorem card_sub (U : Submodule F M) : Fintype.card U = 2 ^ Module.finrank F U := by
  rw [Module.card_eq_pow_finrank (K:=F)]; rfl

theorem card_set (U : Submodule F M) : (Finset.univ.filter (fun x : M => x ∈ U)).card =
    2 ^ Module.finrank F U := by
  rw [← card_sub, Fintype.card_subtype]

theorem outside (Q : Form) (U : Submodule F M) (h : 2^Module.finrank F U < Q.delta) :
    ∃ x, x ∉ U ∧ Q.q x = 0 := by
  by_contra! hn
  have le : Q.zeros ⊆ Finset.univ.filter (fun x : M => x ∈ U) := by
    intro x hx
    simp only [zeros,Finset.mem_filter,Finset.mem_univ,true_and] at hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact Classical.byContradiction (fun hn' => hn x hn' hx)
  have t := Finset.card_le_card le
  rw [card_set] at t
  exact (Nat.not_lt_of_ge t) h

def extend (U : Submodule F M) (a : M) := U ⊔ Submodule.span F {a}

theorem mem_extend {U : Submodule F M} {a x : M} (hx : x ∈ extend U a) :
    ∃ u ∈ U, x=u ∨ x=u+a := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rcases (by decide : ∀ t : F, t=0 ∨ t=1) s with rfl|rfl <;> exact ⟨u,hu,by simp⟩

theorem extend_rank {U : Submodule F M} {a : M} (h : a ∉ U) :
    Module.finrank F (extend U a) = Module.finrank F U + 1 := Submodule.finrank_sup_span_singleton h

theorem extend_rad (Q : Form) {U : Submodule F M} (hr : U ≤ Q.rad)
    (hs : Q.Singular U) {a : M} (ha : Q.q a=0) : Q.Singular (extend U a) := by
  intro x hx
  obtain ⟨u,hu,h|h⟩ := mem_extend hx
  · simpa [h] using hs u hu
  · rw [h,add_comm,Q.add_rad a ⟨u,hr hu⟩,ha,hs u hu,add_zero]

 
theorem outside_pair (Q : Form) (a : M) (U : Submodule F M)
    (h : 256 + 2^Module.finrank F U < 2*Q.delta) :
    ∃ b, b ∉ U ∧ Q.q b=0 ∧ Q.q (b+a)=0 := by
  let T := Q.zeros.map (Equiv.addRight a).toEmbedding
  have hT : T.card=Q.delta := Finset.card_map _
  have hm {b : M} (hb : b ∈ T) : Q.q (b+a)=0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hb
    have hh : a+a=0 := (CodeArithmetic.add_eq_zero_iff_eq a a).2 rfl
    change Q.q ((x+a)+a)=0
    rw [add_assoc,hh,add_zero]
    exact (Finset.mem_filter.mp hx).2
  by_contra! hn
  have subset : Q.zeros ∩ T ⊆ Finset.univ.filter (fun x : M => x ∈ U) := by
    intro b hb
    obtain ⟨hz,ht⟩ := Finset.mem_inter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Classical.byContradiction
      (fun nb => hn b nb (Finset.mem_filter.mp hz).2 (hm ht))⟩
  have le := Finset.card_le_card subset
  rw [card_set] at le
  have us := Finset.card_union_add_card_inter Q.zeros T
  have ub := Finset.card_le_univ (Q.zeros ∪ T)
  have hc : Fintype.card M = 256 := by simp [M,Word]
  rw [hc] at ub
  change _ + _ = Q.delta + T.card at us
  omega

end Form
end Binary57
