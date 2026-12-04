import Binary57.Fibres
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

 

theorem strict_walsh {n} (h : Word n → ℤ) (nn : ∀ x,0≤h x)
    {a b : Word n} (pa : 0<h a) (pb : 0<h b) (ξ : Word n)
    (diff : dot ξ a≠dot ξ b) :
    |walsh h ξ| < ∑ u,h u := by
  let p := fun x => h x*(1+sign (dot ξ x))
  let m := fun x => h x*(1-sign (dot ξ x))
  have pnn (x) : 0≤p x := mul_nonneg (nn x) ((by decide : ∀ t : F,(0:ℤ)≤1+sign t) _)
  have mnn (x) : 0≤m x := mul_nonneg (nn x) ((by decide : ∀ t : F,(0:ℤ)≤1-sign t) _)
  have ps : ∑ x,p x=(∑ x,h x)+walsh h ξ := by simp [p,mul_add,Finset.sum_add_distrib,walsh]
  have ms : ∑ x,m x=(∑ x,h x)-walsh h ξ := by simp [m,mul_sub,Finset.sum_sub_distrib,walsh]
  have ple (x) := Finset.single_le_sum (s:=Finset.univ) (fun u _ => pnn u) (Finset.mem_univ x)
  have mle (x) := Finset.single_le_sum (s:=Finset.univ) (fun u _ => mnn u) (Finset.mem_univ x)
  have p1:=ple a; have m1:=mle a; have p2:=ple b; have m2:=mle b
  rw [ps] at p1 p2; rw [ms] at m1 m2
  dsimp only [p,m] at p1 p2 m1 m2
  rcases (by decide : ∀ x y : F,x≠y → (sign x=1 ∧ sign y= -1) ∨ (sign x= -1 ∧ sign y=1)) _ _ diff with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rw [ha] at p1 m1 <;> rw [hb] at p2 m2 <;> rw [abs_lt] <;> omega

theorem flat_positive {n} (h : Word n → ℤ) (nn : ∀ x,0≤h x)
    (div : ∀ ξ,(∑ u,h u) ∣ walsh h ξ) {a b : Word n} (pa : 0<h a) (pb : 0<h b) :
    h a=h b ∧ ∀ x,h (x+(a+b))=h x := by
  have chars (ξ : Word n) (ne : walsh h ξ≠0) : dot ξ a=dot ξ b := by
    by_contra d
    exact ne (Int.eq_zero_of_abs_lt_dvd (div ξ) (strict_walsh h nn pa pb ξ d))
  have first : walsh (walsh h) a=walsh (walsh h) b := by
    unfold walsh; apply Finset.sum_congr rfl
    intro ξ _
    change walsh h ξ*sign (dot a ξ)=walsh h ξ*sign (dot b ξ)
    by_cases e : walsh h ξ=0
    · rw [e,zero_mul,zero_mul]
    · rw [dot_comm a ξ,dot_comm b ξ,chars ξ e]
  have nonzero : (2:ℤ)^n≠0 := by positivity
  rw [walsh_inversion,walsh_inversion] at first
  refine ⟨mul_left_cancel₀ nonzero first,?_⟩
  intro x
  have sec : walsh (walsh h) (x+(a+b))=walsh (walsh h) x := by
    unfold walsh; apply Finset.sum_congr rfl
    intro ξ _
    change walsh h ξ*sign (dot (x+(a+b)) ξ)=walsh h ξ*sign (dot x ξ)
    by_cases e : walsh h ξ=0
    · rw [e,zero_mul,zero_mul]
    · rw [dot_add_left,dot_add_left,dot_comm a ξ,dot_comm b ξ,chars ξ e,
        show ∀ t : F,t+t=0 by decide,add_zero]
  rw [walsh_inversion,walsh_inversion] at sec
  exact mul_left_cancel₀ nonzero sec

theorem flat_level_divides {n} (h : Word n → ℤ) (nn : ∀ x,0≤h x)
    (div : ∀ ξ,(∑ u,h u) ∣ walsh h ξ) {a : Word n} (pa : 0<h a) :
    h a*((Finset.univ.filter (fun x => 0<h x)).card:ℤ) = ∑ x,h x := by
  have rep (x : Word n) : h x=if 0<h x then h a else 0 := by
    split_ifs with p
    · exact (flat_positive h nn div p pa).1
    · have := nn x; omega
  calc
    _ = ∑ x,if 0<h x then h a else 0 := by rw [← Finset.sum_filter]; simp [mul_comm]
    _ = _ := Finset.sum_congr rfl (fun x _ => (rep x).symm)

end Binary57
