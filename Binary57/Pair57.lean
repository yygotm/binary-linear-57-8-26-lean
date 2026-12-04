import Binary57.Moments57
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60 (lines third_by_lines_on dup_zero shift_power)
open scoped BigOperators Classical

private theorem cancel_twice {n : ℕ} {C : BinaryCode n} (x c : C) : x+c+c = x := by
  have bit : ∀ a b : F, a+b+b=a := by decide
  exact Subtype.ext (funext (fun i => bit _ _))

private theorem sum_without_zero {n : ℕ} {C : BinaryCode n} (j : Fin n) (f : C → ℤ) :
    (∑ x ∈ (Binary58.half C j).erase 0, f x) + f 0 = ∑ x ∈ Binary58.half C j, f x :=
  Finset.sum_erase_add _ _ (by simp [Binary58.half])


theorem pair_moments {C : BinaryCode 57} (hk : rank C=8) (hf : full C) (hi : Function.Injective (column C))
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) (c : C) (j : Fin 57) (hj : c.val j≠0) :
    let t := fun x : C => tval x.val
    let P := (Binary58.half C j).erase 0
    (∑ x ∈ P, t x*t (x+c))=240-19*t c ∧
    (∑ x ∈ P, t x*t (x+c)*(t x+t (x+c)))=13*(t c)^2-329*t c+1840+8*
      lines C Finset.univ-32*lines C (outside c.val) := by
  let t := fun x : C => tval x.val
  let s := outside c.val
  let R := fun x : C => signed s x.val
  let T := fun x : C => t x+t (x+c)
  let B := Binary58.half C j
  let P := B.erase 0
  change (∑ x ∈ P, t x*t (x+c)) = _ ∧ (∑ x ∈ P, t x*t (x+c)*(t x+t (x+c))) = _
  have cardC : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=8 from hk]; decide
  have cardB : (B.card : ℤ)=128 := by
    have h := split_sum c j hj (fun _ => 1)
    change (∑ _x : C, (1:ℤ)) = ∑ _x ∈ B, (1+1:ℤ) at h
    simp only [Finset.sum_const,Finset.card_univ,cardC,nsmul_eq_mul] at h
    omega
  have nout : (s.card:ℤ)=31-2*t c := by
    have hh := outside_card c.val
    have hw := weight_t (ev c)
    change (outside c.val).card + hammingNorm c.val=57 at hh
    dsimp [s,t]; omega
  have hR (x : C) : R x=5-2*T x := by
    have ha := weight_t (ev x)
    have hb := weight_t (ev (x+c))
    change (hammingNorm (x.val+c.val):ℤ)=_ at hb
    dsimp [R,s,T,t]
    rw [signed_outside]
    change 57-(hammingNorm x.val:ℤ)-(hammingNorm (x.val+c.val):ℤ)=5-2*(tval x.val+tval (x+c).val)
    linarith only [ha,hb]
  have hsym (x : C) : R (x+c)=R x := by
    rw [hR,hR]; simp only [T,cancel_twice]; ring
  have halves (f : ℤ→ℤ) : ∑ x : C, f (R x) = 2 * ∑ x ∈ B, f (R x) := by
    rw [split_sum c j hj]; simp only [hsym, Finset.sum_add_distrib, two_mul,B]
  have v1 := halves (fun v => v)
  have v2 := halves (fun v => v^2)
  have v3 := halves (fun v => v^3)
  change (∑ x : C, signed s x.val) = _ at v1
  change (∑ x : C, (signed s x.val)^2) = _ at v2
  change (∑ x : C, (signed s x.val)^3) = _ at v3
  rw [signed_first hf] at v1
  rw [signed_second,dup_zero hi,hk,nout] at v2
  rw [third_by_lines_on hf,hk] at v3
  obtain ⟨e1,e2,e3⟩ := shift_power B R T 5 2 hR
  change 0 = 2*(∑ x ∈ B,R x) at v1
  change 2^8*((31-2*t c)+2*0) = 2*(∑ x ∈ B,(R x)^2) at v2
  change 2^8*(6*lines C s) = 2*(∑ x ∈ B,(R x)^3) at v3
  rw [e1,cardB] at v1
  rw [e2,cardB] at v2
  rw [e3,cardB] at v3
  obtain ⟨_,g2,g3⟩ := shifted_all hk hf hi ev
  have sq (x : C) : (T x)^2 = ((t x)^2+(t (x+c))^2) + 2*(t x*t (x+c)) := by dsimp [T]; ring
  have cu (x : C) : (T x)^3 = ((t x)^3+(t (x+c))^3) +
      3*(t x*t (x+c)*(t x+t (x+c))) := by dsimp [T]; ring
  have ss := split_sum c j hj (fun x => (t x)^2)
  have sc := split_sum c j hj (fun x => (t x)^3)
  change (∑ x : C, (tval x.val)^2) = ∑ x ∈ B, ((t x)^2+(t (x+c))^2) at ss
  change (∑ x : C, (tval x.val)^3) = ∑ x ∈ B, ((t x)^3+(t (x+c))^3) at sc
  rw [g2] at ss
  rw [g3] at sc
  have hh2 : (∑ x ∈ B, (T x)^2) = (1312) +
      2*∑ x ∈ B, t x*t (x+c) := by
    simp_rw [sq]; rw [Finset.sum_add_distrib,← ss,← Finset.mul_sum]
  have hh3 : (∑ x ∈ B, (T x)^3) = (3920-24*lines C Finset.univ) +
      3*∑ x ∈ B, t x*t (x+c)*(t x+t (x+c)) := by
    simp_rw [cu]; rw [Finset.sum_add_distrib,← sc,← Finset.mul_sum]
  rw [hh2] at v2
  rw [hh2,hh3] at v3
  have p2 := sum_without_zero j (fun x : C => t x*t (x+c))
  have p3 := sum_without_zero j (fun x : C => t x*t (x+c)*(t x+t (x+c)))
  have zero : t 0 = -13 := tval_zero 57
  simp only [zero,zero_add] at p2 p3
  change (∑ x ∈ P, t x*t (x+c)) + -13*t c = ∑ x ∈ B, t x*t (x+c) at p2
  change (∑ x ∈ P, t x*t (x+c)*(t x+t (x+c))) + -13*t c*(-13+t c) =
    ∑ x ∈ B, t x*t (x+c)*(t x+t (x+c)) at p3
  change _ = 240 - 19*t c ∧
         _ = 13*(t c)^2-329*t c+1840+8*lines C Finset.univ-32*lines C s
  constructor <;> nlinarith only [p2,p3,v1,v2,v3]

end Binary57
