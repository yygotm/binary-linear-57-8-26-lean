import Binary57.Normalization
import Binary57.Counts
import Binary57.Transfer

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private theorem no_large_zero_set (Q : Form)
    (bound : ∀ U : Submodule F M, Q.Singular U → Module.finrank F U ≤ 5)
    (hr : Q.rdim=4) (h : Q.onRad=0) (hz : Q.delta=160) : False := by
  have rs := Q.rad_singular h
  obtain ⟨a,ha,qa⟩ := Q.outside Q.rad (by change 2^Q.rdim < Q.delta; rw [hr,hz]; decide)
  let U := Form.extend Q.rad a
  have du : Module.finrank F U = 5 := (Form.extend_rank ha).trans (by change Q.rdim+1=5; omega)
  have su : Q.Singular U := Q.extend_rad le_rfl rs qa
  obtain ⟨b,hb,qb,qba⟩ := Q.outside_pair a U (by rw [du,hz]; decide)
  have sv : Q.Singular (Form.extend U b) := by
    intro x hx
    obtain ⟨u,hu,hx|hx⟩ := Form.mem_extend hx
    · exact hx ▸ su u hu
    · obtain ⟨t,ht,hu|hu⟩ := Form.mem_extend hu
      · rw [hx,hu,add_comm,Q.add_rad b ⟨t,ht⟩,qb,rs t ht,add_zero]
      · rw [hx,hu,show (t+a)+b=(b+a)+t by abel,Q.add_rad (b+a) ⟨t,ht⟩,qba,rs t ht,add_zero]
  have H := bound _ sv
  rw [Form.extend_rank hb,du] at H
  omega

private theorem balanced_rank (Q : Form)
    (bound : ∀ U : Submodule F M, Q.Singular U → Module.finrank F U ≤ 5)
    (hz : Q.delta=128) (hn : Q.onRad≠0) (hr : Q.rdim∈({2,4,6,8} : Finset ℕ)) :
    Q.rdim=2 ∨ Q.rdim=4 := by
  have kd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  have de := (Submodule.equivMapOfInjective Q.rad.subtype Q.rad.subtype_injective Q.onRad.ker).finrank_eq
  change Module.finrank F Q.onRad.ker=Module.finrank F Q.singularRad at de
  change Module.finrank F Q.onRad.ker+1=Q.rdim at kd
  have ub := bound _ Q.singularRad_q
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · have dim : Module.finrank F Q.singularRad=5 := by omega
    obtain ⟨a,ha,qa⟩ := Q.outside Q.singularRad (by rw [dim,hz]; decide)
    have he := bound _ (Q.extend_rad Q.singularRad_le Q.singularRad_q qa)
    rw [Form.extend_rank ha,dim] at he
    omega
  · omega

 
def Candidate (δ r : ℕ) : Prop :=
  (δ=96 ∧ r=4) ∨ (δ=112 ∧ r=2) ∨ (δ=120 ∧ r=0) ∨
  (δ=128 ∧ (r=2 ∨ r=4)) ∨ (δ=136 ∧ r=0) ∨ (δ=144 ∧ r=2)

theorem form_candidates (Q : Form)
    (bound : ∀ U : Submodule F M, Q.Singular U → Module.finrank F U ≤ 5) :
    Candidate Q.delta Q.rdim := by
  rcases Q.counts with ⟨hz,hn,hr⟩|⟨h,others⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,balanced_rank Q bound hz hn hr⟩)))
  · have dim := bound _ (Q.rad_singular h)
    change Q.rdim ≤ 5 at dim
    have exclude192 (r : Q.rdim=6) (z : Q.delta=192) : False := by
      obtain ⟨a,ha,qa⟩ := Q.outside Q.rad (by change 2^Q.rdim < Q.delta; rw [r,z]; decide)
      have b := bound _ (Q.extend_rad le_rfl (Q.rad_singular h) qa)
      rw [Form.extend_rank ha] at b
      change Q.rdim+1 ≤ 5 at b
      omega
    rcases others with ⟨r,z|z⟩|⟨r,z|z⟩|⟨r,z|z⟩|⟨r,z|z⟩|⟨r,_⟩
    all_goals first | exact (exclude192 r z).elim | exact (no_large_zero_set Q bound r h z).elim | (unfold Candidate; omega)

 
noncomputable def delta {n : ℕ} (C : BinaryCode n) : ℕ :=
  (Finset.univ.filter (fun x : C => 4 ∣ hammingNorm x.val)).card

 
def radical {n : ℕ} (C : BinaryCode n) : Submodule F C where
  carrier := {x | ∀ y : C, dot y.val x.val = 0}
  zero_mem' := by intro y; simp [dot]
  add_mem' := by intro x z hx hz y; rw [Submodule.coe_add,dot_add_right,hx,hz,add_zero]
  smul_mem' := by
    intro s x hx
    rcases (by decide : ∀ t : F, t=0 ∨ t=1) s with rfl|rfl
    · intro y; simp [dot]
    · simpa using hx

theorem delta_coordinates {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) : (codeForm e ev).delta = delta C := by
  classical
  have h (x : M) : (codeForm e ev).q x=0 ↔ 4 ∣ hammingNorm (e x).val := by
    change ((hammingNorm (e x).val / 2 : ℕ) : ZMod 2)=0 ↔ _
    rw [ZMod.natCast_eq_zero_iff]
    have := ev (e x); omega
  unfold Form.delta Form.zeros delta
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (e.toEquiv.subtypeEquiv h)

theorem radical_coordinates {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) :
    (codeForm e ev).rdim = Module.finrank F (radical C) := by
  let Q := codeForm e ev
  have eq : Q.rad.map e.toLinearMap = radical C := by
    ext c
    constructor
    · rintro ⟨a,ha,rfl⟩ y
      obtain ⟨z,rfl⟩ := e.surjective y
      have hh := code_polar e ev z a
      rw [overlap_mod] at hh
      change Q.B a=0 at ha
      change dot z (Q.B a)=dot (e z).val (e a).val at hh
      change dot (e z).val (e a).val=0
      rw [← hh,ha]
      simp [dot]
    · intro hc
      obtain ⟨a,rfl⟩ := e.surjective c
      refine ⟨a,?_,rfl⟩
      change Q.B a=0
      apply (dotHom_eq_zero _).mp
      apply AddMonoidHom.ext
      intro z
      change dot z (Q.B a)=0
      rw [code_polar e ev,overlap_mod]
      exact hc (e z)
  rw [← eq]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective Q.rad).finrank_eq

 
theorem candidates {C : BinaryCode 57} (hk : rank C = 8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) :
    Candidate (delta C) (Module.finrank F (radical C)) := by
  let e := coordinates C hk
  rw [← delta_coordinates e ev,← radical_coordinates e ev]
  exact form_candidates _ (singular_dimension e hd ev)

 
theorem stageOne (d26 : Binary58.NoCode 55 7 26) :
    (∃ C : BinaryCode 57, rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    (∃ E : BinaryCode 57, rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧
      (∀ x : E, 2 ∣ hammingNorm x.val) ∧ full E ∧ Function.Injective (column E) ∧
      Candidate (delta E) (Module.finrank F (radical E))) := by
  constructor
  · rintro ⟨C,hk,hd⟩
    obtain ⟨E,he,ed,ev,hf,hi⟩ := normalize d26 hk hd
    exact ⟨E,he,ed,ev,hf,hi,candidates he ed ev⟩
  · rintro ⟨E,hk,hd,_⟩
    exact ⟨E,hk,hd⟩

end Binary57
