import Binary57.Geometry

namespace Binary57.Form
open BinaryBasics CodeArithmetic
open scoped Classical BigOperators

theorem gauss_count (Q : Form) :
    (∑ x, sign (Q.q x)) = 2*(Q.delta : ℤ)-256 := by
  have eq (x : M) : sign (Q.q x) = (if Q.q x=0 then 2 else 0 : ℤ)-1 := by
    by_cases h : Q.q x=0 <;> simp [sign,h]
  simp_rw [eq]
  simp [delta,zeros,Finset.sum_sub_distrib,Finset.sum_ite, M, Word, F,
    mul_comm]

 
theorem gauss_radical (Q : Form) :
    (∑ x, sign (Q.q x))^2 = if Q.onRad=0 then (2:ℤ)^(8+Q.rdim) else 0 := by
  classical
  have pairs : (∑ x, sign (Q.q x))^2 =
      ∑ x, ∑ a, sign (Q.q x) * sign (Q.q (x+a)) := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    exact (Equiv.sum_comp (Equiv.addLeft x) (fun a => sign (Q.q x)*sign (Q.q a))).symm
  have product (x a : M) : sign (Q.q x)*sign (Q.q (x+a)) =
      sign (Q.q a)*sign (dot x (Q.B a)) := by
    rw [Q.law,Q.zero,add_zero,sign_add,sign_add]
    calc
      _ = (sign (Q.q x)*sign (Q.q x))*(sign (Q.q a)*sign (dot x (Q.B a))) := by ring
      _ = _ := by rw [sign_sq,one_mul]
  rw [pairs,Finset.sum_comm]
  simp_rw [product,← Finset.mul_sum,char_orthogonal]
  have sub : ∑ a : M, sign (Q.q a)*(if Q.B a=0 then (2:ℤ)^8 else 0) =
      (∑ a : Q.rad, sign (Q.onRad a))*(2:ℤ)^8 := by
    rw [Finset.sum_mul]
    let f := fun a : M => sign (Q.q a)*(2:ℤ)^8
    change _ = ∑ a : Q.rad, f a.val
    rw [← Finset.sum_subtype (Finset.univ.filter (fun a : M => a ∈ Q.rad))
      (fun a => by simp : ∀ a : M, a ∈ Finset.univ.filter (fun z => z ∈ Q.rad) ↔ a ∈ Q.rad) f,
      Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases hb : Q.B a=0 <;> simp [LinearMap.mem_ker,hb,f]
  rw [sub]
  have ch := char_sum Q.onRad.toAddMonoidHom
  change ∑ a : Q.rad, sign (Q.onRad a) = _ at ch
  rw [ch]
  have iff0 : Q.onRad.toAddMonoidHom=0 ↔ Q.onRad=0 := by
    constructor
    · intro h; ext a; exact DFunLike.congr_fun h a
    · intro h; rw [h]; rfl
  rw [if_congr iff0 rfl rfl]
  rw [card_sub Q.rad]
  by_cases h : Q.onRad=0 <;> simp [h,pow_add,mul_comm,rdim]

 

theorem radical_even (Q : Form) : 2 ∣ Q.rdim := by
  obtain ⟨T,ht⟩ := Submodule.exists_isCompl Q.rad
  let L := Q.onRad.comp (Q.rad.projectionOnto T ht)
  let P : Form := {
    B := Q.B
    q := fun x => Q.q x + L x
    zero := by simp [Q.zero]
    law := by
      intro x a
      dsimp only
      rw [Q.law, map_add, Q.zero, map_zero]
      abel }
  have hp : P.onRad=0 := by
    ext a
    change Q.q a.val + Q.onRad (Q.rad.projectionOnto T ht a.val) = 0
    rw [Submodule.projectionOnto_apply_left]
    exact (by decide : ∀ v : F, v+v=0) _
  have sq := P.gauss_radical
  simp only [hp,ite_true] at sq
  let z := ∑ x, sign (P.q x)
  change z^2 = (2:ℤ)^(8+Q.rdim) at sq
  have ht' : z.natAbs^2 = 2^(8+Q.rdim) := by
    simpa only [Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl] using congrArg Int.natAbs sq
  have hf := congrArg (fun n : ℕ => n.factorization 2) ht'
  simp only [Nat.prime_two.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
    nsmul_eq_mul,Finsupp.single_eq_same] at hf
  omega

 
theorem counts (Q : Form) :
    (Q.delta=128 ∧ Q.onRad≠0 ∧ Q.rdim ∈ ({2,4,6,8} : Finset ℕ)) ∨
    (Q.onRad=0 ∧ ((Q.rdim=0 ∧ (Q.delta=120 ∨ Q.delta=136)) ∨
      (Q.rdim=2 ∧ (Q.delta=112 ∨ Q.delta=144)) ∨
      (Q.rdim=4 ∧ (Q.delta=96 ∨ Q.delta=160)) ∨
      (Q.rdim=6 ∧ (Q.delta=64 ∨ Q.delta=192)) ∨
      (Q.rdim=8 ∧ Q.delta=256))) := by
  have le := Q.B.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at le
  change _ + Q.rdim = 8 at le
  have ev := Q.radical_even
  have vals : Q.rdim=0 ∨ Q.rdim=2 ∨ Q.rdim=4 ∨ Q.rdim=6 ∨ Q.rdim=8 := by omega
  have gs := Q.gauss_radical
  rw [Q.gauss_count] at gs
  by_cases hc : Q.onRad=0
  · right; refine ⟨hc,?_⟩
    simp only [hc,ite_true] at gs
    have pos : 0 < Q.delta := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Q.zero⟩⟩
    rcases vals with h|h|h|h|h
    all_goals
      rw [h] at gs ⊢
      norm_num at gs ⊢
    all_goals first
      | have eq : (2*(Q.delta:ℤ)-256)^2=16^2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> omega
      | have eq : (2*(Q.delta:ℤ)-256)^2=32^2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> omega
      | have eq : (2*(Q.delta:ℤ)-256)^2=64^2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> omega
      | have eq : (2*(Q.delta:ℤ)-256)^2=128^2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> omega
      | have eq : (2*(Q.delta:ℤ)-256)^2=256^2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> omega
  · left
    simp only [hc,ite_false] at gs
    have zero : 2*(Q.delta:ℤ)-256=0 := by simpa using gs
    have ne : Q.rdim≠0 := by
      intro h
      have k : Q.rad=⊥ := Submodule.finrank_eq_zero.mp h
      apply hc
      ext a
      have az : a.val=0 := by simpa [k] using a.property
      change Q.q a.val=0
      rw [az,Q.zero]
    exact ⟨by omega,hc,by simpa using vals.resolve_left ne⟩

end Binary57.Form
