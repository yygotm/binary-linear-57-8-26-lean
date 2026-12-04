import Binary57.ProductIdentity
import CodeArithmetic.Quadratic
namespace Binary57.Thirty
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

abbrev V := Word 6
def spike (x : V) : ℤ := if x=0 then 1 else 0
def indicator (P : Finset V) (x : V) : ℤ := if x∈P then 1 else 0

theorem spectral_square (q : V → F) (deg : degreeLE 2 q) (non : (∑ x,sign (q x))^2≠0) (a : V) :
    (walsh (fun x => sign (q x)) a)^2=0 ∨
    (walsh (fun x => sign (q x)) a)^2=(∑ x,sign (q x))^2 := by
  let B := CodeArithmetic.polarMap deg
  let h (x:V) := q x+dot a x
  have orig := hasPolar_of_degree deg
  have hp : HasPolar h B := by
    intro x y; unfold h; rw [dot_add_right,orig x y]; simp [dot,Finset.mul_sum] <;> abel
  have sq := gauss_squared hp
  have old := gauss_squared orig
  have split (x:V) : sign (h x)=sign (q x)*sign (dot a x) := sign_add _ _
  simp_rw [split] at sq
  have e := old.resolve_left non; exact sq.imp_right (fun j => j.trans e.symm)

theorem weight_transform {C : BinaryCode 30} (e : V ≃ₗ[F] C) (a:V) (na : a≠0) :
    (32:ℤ)∣walsh (fun x => (wt (e x).val:ℤ)) a := by
  let l (i : Fin 30) := (lincol C i).toAddMonoidHom.comp e.toAddMonoidHom
  have eq (x:V) : 2*(wt (e x).val:ℤ)=30-∑ i,sign (l i x) := by
    have s := signed_univ (e x).val; change (∑ i,sign (l i x))=30-2*(wt (e x).val:ℤ) at s; omega
  have rows := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => congrArg (·*sign (dot a x)) (eq x))
  simp only [sub_mul,Finset.sum_mul,Finset.sum_sub_distrib] at rows
  have ch : (∑ x,sign (dot a x))=0 := by
    simp_rw [dot_comm a]; rw [char_orthogonal,if_neg na]
  have col (i : Fin 30) : (∑ x,sign (l i x)*sign (dot a x))=if l i=dotHom a then 64 else 0 := by
    simp_rw [dot_comm a]; exact Chart.char_pair (l i) (dotHom a)
  rw [←Finset.mul_sum, ch,mul_zero,zero_sub,Finset.sum_comm (f:=fun x i => sign (l i x)*sign (dot a x))] at rows
  simp_rw [col] at rows
  have dup : (64:ℤ)∣∑ i:Fin 30,if l i=dotHom a then (64:ℤ) else 0 :=
    Finset.dvd_sum (fun i _ => by split_ifs <;> simp)
  obtain ⟨m,hm⟩ := dup
  refine ⟨-m,?_⟩
  simp_rw [mul_assoc] at rows
  rw [←Finset.mul_sum] at rows; change 2*walsh (fun x => (wt (e x).val:ℤ)) a=_ at rows; omega

theorem fourier_exclusion {C : BinaryCode 30} (e:V ≃ₗ[F] C) (q : V → F) (deg : degreeLE 2 q)
    (P : Finset V) (row : ∀ x:V,(wt (e x).val:ℤ)=15+sign (q x)+4*indicator P x-16*spike x)
    (sizes : (P.card=8 ∧ (∑ x,sign (q x))= -16) ∨ (P.card=12 ∧ (∑ x,sign (q x))= -32)) : False := by
  let f (x:V) := sign (q x)
  let g := indicator P
  let G : ℤ := ∑ x,f x
  have zero : walsh f 0=G := by simp [walsh,G,dot,sign]
  have non : G≠0 := by rcases sizes with h|h <;> change (∑ x,sign (q x))≠0 <;> rw [h.2] <;> decide
  have fsq (x:V) : (f x)^2=1 := by rw [pow_two]; exact sign_sq _
  have gs (x:V) : (g x)^2=if x∈P then 1 else 0 := by simp [g,indicator,ite_pow]
  have pc := parseval f
  simp only [fsq,Finset.sum_const,Finset.card_univ,show Fintype.card V=64 by decide,nsmul_eq_mul] at pc
  have pg := parseval g
  simp only [gs,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter] at pg
  have low (a:V) : 16*G^2≤16*(walsh f a)^2+G^2*(walsh g a)^2 := by
    rcases spectral_square q deg (pow_ne_zero _ non) a with null|equal
    · change (walsh f a)^2=0 at null
      have z : walsh f a=0 := by nlinarith
      have na : a≠0 := by rintro rfl; exact non (zero.symm.trans z)
      have ch : (∑ x,sign (dot a x))=0 := by simp_rw [dot_comm a]; rw [char_orthogonal,if_neg na]
      have sp : (∑ x,spike x*sign (dot a x))=1 := by simp [spike,ite_mul,dot,sign]
      have tr := weight_transform e a na
      have law : walsh (fun x => (wt (e x).val:ℤ)) a=4*walsh g a-16 := by
        unfold walsh; simp_rw [row,sub_mul,add_mul,mul_assoc]
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
          ch,mul_zero,zero_add,←Finset.mul_sum,←Finset.mul_sum,sp,mul_one]
        change walsh f a+4*walsh g a-16=_; rw [z,zero_add]; rfl
      rw [law] at tr; obtain ⟨v,hv⟩ := tr
      have sq : 16≤(walsh g a)^2 := by
        by_cases b : v<0
        · have t : walsh g a≤ -4 := by omega
          nlinarith [mul_nonneg (show 0≤ -4-walsh g a by omega) (show 0≤4-walsh g a by omega)]
        · have t : 4≤walsh g a := by omega
          nlinarith [mul_nonneg (show 0≤walsh g a-4 by omega) (show 0≤walsh g a+4 by omega)]
      rw [null]; nlinarith [mul_nonneg (sq_nonneg G) (sub_nonneg.mpr sq)]
    · change (walsh f a)^2=G^2 at equal; rw [equal]; nlinarith [mul_nonneg (sq_nonneg G) (sq_nonneg (walsh g a))]
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => low a)
  simp only [Finset.sum_const,Finset.card_univ,show Fintype.card V=64 by decide,nsmul_eq_mul,
    Finset.sum_add_distrib,←Finset.mul_sum] at all
  rw [pc,pg] at all
  rcases sizes with h|h
  all_goals obtain ⟨s,t⟩ := h; change G=_ at t; rw [s,t] at all; norm_num at all

end Binary57.Thirty
