import Binary57.DoubleLayer
import Binary57.PeakFrequency
namespace Binary57.DoublePeak
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem parseval4 (k : V → ℤ) : ∑ ξ,(walsh k ξ)^2=16*∑ x,(k x)^2 := by
  have swap (a : V) : walsh (walsh k) a=16*k a := walsh_inversion k a
  have row (ξ : V) : (walsh k ξ)^2=∑ x,k x*(walsh k ξ*sign (dot x ξ)) := by
    conv_lhs => rw [pow_two]; enter [1]; unfold walsh
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; rw [dot_comm ξ]; ring
  rw [Finset.sum_congr rfl (fun x _ => row x),Finset.sum_comm]
  have col (x : V) : (∑ ξ,k x*(walsh k ξ*sign (dot x ξ)))=16*(k x)^2 := by
    rw [←Finset.mul_sum,show (∑ ξ,walsh k ξ*sign (dot x ξ))=walsh (walsh k) x from rfl,swap]; ring
  simp only [col,Finset.mul_sum]

theorem twisted4 (k : V → ℤ) (d : V) :
    ∑ ξ,(walsh k ξ)^2*sign (dot d ξ)=16*∑ x,k x*k (x+d) := by
  have row (ξ : V) : (walsh k ξ)^2*sign (dot d ξ)=∑ x,k x*(walsh k ξ*sign (dot (x+d) ξ)) := by
    conv_lhs => enter [1]; rw [pow_two]; enter [1]; unfold walsh
    rw [Finset.sum_mul,Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
    rw [dot_add_left,sign_add,dot_comm ξ x]; ring
  rw [Finset.sum_congr rfl (fun x _ => row x),Finset.sum_comm]
  have col (x : V) : (∑ ξ,k x*(walsh k ξ*sign (dot (x+d) ξ)))=16*(k x*k (x+d)) := by
    rw [←Finset.mul_sum,show (∑ ξ,walsh k ξ*sign (dot (x+d) ξ))=walsh (walsh k) (x+d) from rfl,
      walsh_inversion]; ring
  simp only [col,Finset.mul_sum]

variable {d : V} (D : Layer d)
theorem Layer.two_transform (ne : d≠0) (l : D.l=0) (c : D.c=0) (ξ : V) :
    walsh D.T ξ=(if dot d ξ=0 then 2 else 0)+2*walsh D.k ξ := by
  rw [D.transform_parts]; congr 1
  have eq (x : V) : smallBit d D.l D.c x=atom 0 x+atom d x := by
    rw [l,c]; by_cases z : x=0 <;> by_cases w : x=d <;> simp_all [smallBit,bitValue,spike,atom,dot] <;> decide
  unfold walsh; simp only [eq,add_mul,Finset.sum_add_distrib,atom,ite_mul,one_mul,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,show dot ξ 0=0 by simp [dot],show sign 0=1 by decide,dot_comm ξ d]
  by_cases h : dot d ξ=0 <;> simp [h,sign]

theorem Layer.flat_stats (ne : d≠0) (w : D.width=2) :
    ∃ k : ℤ,0<k ∧ 4%k=0 ∧ (∀ x,D.k x=0 ∨ D.k x=k) ∧
      (∑ x,(D.k x)^2)=4*k ∧
      (∀ ξ,walsh D.k ξ=0 ∨ walsh D.k ξ=4 ∨ walsh D.k ξ= -4) ∧
      (Finset.univ.filter (fun ξ => walsh D.k ξ≠0)).card=4*k ∧
      2*(D.Freq:ℤ)≤4*k := by
  obtain ⟨l,c⟩ : D.l=0 ∧ D.c=0 := by rcases D.width_cases ne with h|h|h|h <;> simp_all
  have mass := D.k_mass ne; rw [w] at mass
  have four : (∑ x,D.k x)=4 := by omega
  have vals (ξ : V) : walsh D.k ξ=0 ∨ walsh D.k ξ=4 ∨ walsh D.k ξ= -4 := by
    by_cases z : ξ=0
    · subst ξ; right; left; simpa [walsh,dot,sign] using four
    have tr := D.two_transform ne l c ξ
    by_cases inside : dot d ξ=0
    · rw [if_pos inside] at tr; have := D.inner ξ z inside; omega
    · rw [if_neg inside] at tr; have := D.outer ξ inside; omega
  have div (ξ) : (∑ x,D.k x)∣walsh D.k ξ := by rw [four]; rcases vals ξ with h|h|h <;> rw [h] <;> decide
  have pos : ∃ a,0<D.k a := by
    by_contra! h; have z (a) := le_antisymm (h a) (D.k_nonneg a); simp [z] at four
  obtain ⟨a,pa⟩ := pos
  let k := D.k a
  have levels (x) : D.k x=0 ∨ D.k x=k := by
    by_cases p : 0<D.k x
    · exact Or.inr (flat_positive D.k D.k_nonneg div p pa).1
    · exact Or.inl (by have := D.k_nonneg x; omega)
  have eq := flat_level_divides D.k D.k_nonneg div pa
  rw [four] at eq
  have rem : 4%k=0 := Int.emod_eq_zero_of_dvd ⟨_,eq.symm⟩
  have sq (x) : (D.k x)^2=k*D.k x := by rcases levels x with h|h <;> rw [h] <;> ring
  have sums : ∑ x,(D.k x)^2=4*k := by simp only [sq,←Finset.mul_sum,four]; ring
  refine ⟨k,pa,rem,levels,sums,vals,?_,?_⟩
  · have each (ξ) : (walsh D.k ξ)^2=16*(if walsh D.k ξ≠0 then 1 else 0) := by rcases vals ξ with h|h|h <;> rw [h] <;> decide
    have e := parseval4 D.k
    simp only [each,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,sums] at e
    omega
  · have p := parseval4 D.k; have t := twisted4 D.k d
    have row (ξ : V) : (walsh D.k ξ)^2-(walsh D.k ξ)^2*sign (dot d ξ)=
        32*(if dot d ξ≠0 ∧ walsh D.T ξ≠0 then 1 else 0) := by
      have tr := D.two_transform ne l c ξ
      by_cases h : dot d ξ=0
      · simp [h,sign]
      · simp only [if_neg h] at tr
        rcases vals ξ with v|v|v <;> rw [v] at tr ⊢ <;> simp [h,tr,sign]
    have subt := Finset.sum_congr (s₁:=Finset.univ) rfl (fun ξ _ => row ξ)
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,p,t,sums,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at subt
    have nn := Finset.sum_nonneg (s:=Finset.univ) (fun x _ => mul_nonneg (D.k_nonneg x) (D.k_nonneg (x+d)))
    change 16*(4*k)-16*(∑ x,D.k x*D.k (x+d))=32*(D.Freq:ℤ) at subt
    omega
end Binary57.DoublePeak
