import Binary57.PeakSpectrum
import Binary57.PeakGraph
namespace Binary57.PeakGraph
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def orth7 (ρ : Word 4) := Finset.univ.filter (fun ξ => ξ≠0 ∧ dot ρ ξ=0)

theorem seven_card : ∀ ρ : Word 4,ρ≠0 → (orth7 ρ).card=7 := by decide +kernel
theorem orth_table : ∀ ρ : Word 4,ρ≠0 → ∀ x : Word 4,
    (∑ ξ∈insert 0 (orth7 ρ),sign (dot ξ x))=if x=0 ∨ x=ρ then 8 else 0 := by decide +kernel

theorem orth_sum (ρ : Word 4) (ne : ρ≠0) (T : Word 4 → ℤ) :
    ∑ ξ∈insert 0 (orth7 ρ),walsh T ξ=8*(T 0+T ρ) := by
  unfold walsh; rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,orth_table ρ ne,mul_ite,mul_zero]
  have row (x : Word 4) : (if x=0 ∨ x=ρ then T x*8 else 0)=
      (if x=0 then T x*8 else 0)+(if x=ρ then T x*8 else 0) := by
    by_cases a : x=0 <;> by_cases b : x=ρ <;> simp_all
  simp_rw [row]; rw [Finset.sum_add_distrib]; simp; ring

theorem incidence_counts (ρ : Word 4) (ne : ρ≠0) (T : Word 4 → ℤ)
    (nn : ∀ x,0≤T x) (ten : ∑ x,T x=10) (af : degreeLE 1 (fun x => ((T x):F)))
    (hit : orth7 ρ → Bool)
    (wh : ∀ ξ : orth7 ρ,walsh T ξ.val=if hit ξ then -6 else 2) :
    let n := (Finset.univ.filter (fun ξ => hit ξ)).card
    n=0 ∨ n=1 ∨ n=3 := by
  classical
  let S := Finset.univ.filter (fun ξ => hit ξ)
  change S.card=0 ∨ S.card=1 ∨ S.card=3
  by_cases non : ∃ x,((T x):F)≠0
  · obtain ⟨l,w⟩ := affine_ten nn ten af non
    have inj (a b : orth7 ρ) (ha : a∈S) (hb : b∈S) : a=b := by
      have eq (t : orth7 ρ) (ht : t∈S) : t.val=l := by
        by_contra nz
        have h := w t.val (Finset.mem_filter.mp t.property).2.1 nz
        rw [wh,if_pos ((Finset.mem_filter.mp ht).2)] at h; norm_num at h
      exact Subtype.ext ((eq a ha).trans (eq b hb).symm)
    have := Finset.card_le_one.mpr (fun a ha b hb => inj a b ha hb)
    omega
  · push_neg at non
    have even (x) : 2∣T x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (non x)
    have w := orth_sum ρ ne T
    have zero : 0∉orth7 ρ := by simp [orth7]
    rw [Finset.sum_insert zero,show walsh T 0=10 by simpa [walsh,dot,sign] using ten,
      ←Finset.sum_coe_sort (orth7 ρ) (walsh T)] at w
    have row (ξ : orth7 ρ) : walsh T ξ.val=2-8*(if hit ξ then (1:ℤ) else 0) := by rw [wh]; cases hit ξ <;> decide
    have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun ξ _ => row ξ)
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter] at eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,seven_card ρ ne,nsmul_eq_mul,mul_one] at eq
    change (∑ ξ : orth7 ρ,walsh T ξ.val)=7*2-8*S.card at eq
    have := even 0; have := even ρ; have := nn 0; have := nn ρ; omega
end Binary57.PeakGraph
