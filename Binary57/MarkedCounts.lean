import Binary57.ProductIdentity
import Binary57.ChartSupport
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 6144
noncomputable def nonsing {n} (C : BinaryCode n) := (selected C).filter (fun i => halfBit (rep C i).val=1)
noncomputable def ones {n} {C : BinaryCode n} (s : Finset (Fin n)) (c : C) : ℕ := ∑ i∈s,(c.val i).val

theorem lambda_counts {n} {C : BinaryCode n} (c:C) :
    lambda c=((selected C).card:ℤ)-2*(nonsing C).card-2*ones (selected C) c+4*ones (nonsing C) c := by
  have row (i : Fin n) : chi (rep C i)*sign (c.val i)=
      1-2*(if halfBit (rep C i).val=1 then (1:ℤ) else 0)-2*((c.val i).val:ℤ)+
      4*(if halfBit (rep C i).val=1 then ((c.val i).val:ℤ) else 0) :=
    (by decide : ∀ a b:F,sign a*sign b=1-2*(if a=1 then (1:ℤ) else 0)-2*(b.val:ℤ)+4*(if a=1 then (b.val:ℤ) else 0)) _ _
  unfold lambda; simp_rw [row]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,nonsing,ones,Nat.cast_sum]

theorem lambda_le {n} {C : BinaryCode n} (c:C) : lambda c≤(selected C).card := by
  have h := Finset.sum_le_sum (s:=selected C) (fun (i:Fin n) _ =>
    (by decide : ∀ a b:F,sign a*sign b≤1) (halfBit (rep C i).val) (c.val i))
  simpa [lambda,chi] using h

theorem marked_group {n q r} {C : BinaryCode n} (D : Chart C q r)
    (hr : Module.finrank F (radical C)=r) : selected C=D.group 0 := by
  ext i; simp only [selected,Chart.group,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h; apply AddMonoidHom.ext; intro u; exact h (D.word 0 u) (D.root u)
  · intro eq x hx; rw [←D.root_range hr] at hx; obtain ⟨u,rfl⟩ := hx
    exact DFunLike.congr_fun eq u

theorem all_marked {n} {C : BinaryCode n} (hr : Module.finrank F (radical C)=0) :
    selected C=Finset.univ := by
  have bot := Submodule.finrank_eq_zero.mp hr
  ext i; simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  intro x hx; rw [bot] at hx
  have z : x=0 := hx; simp [z]

theorem ones_le {n} {C : BinaryCode n} (s : Finset (Fin n)) (c:C) : ones s c≤s.card := by
  have h := Finset.sum_le_sum (s:=s) (fun i _ => Nat.le_of_lt_succ (c.val i).val_lt)
  simpa [ones] using h

theorem many_136 {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (branch : delta C=136) (hr : Module.finrank F (radical C)=0) (c:C) (hw:wt c.val=44) :
    33≤(nonsing C).card := by
  have nz : c≠0 := by rintro rfl; simp [wt] at hw
  have nr : c∉radical C := by rw [Submodule.finrank_eq_zero.mp hr]; exact nz
  obtain ⟨j,hj⟩ := active_bit nz
  have eq := product_identity hk hf hi ev (by omega) c nr j hj
  have pos := product_nonneg hd ev c j hj
  have t : tval c.val=9 := by unfold tval; rw [show hammingNorm c.val=44 from hw]; decide
  have o : bitOdd c.val=1 := by rw [bitOdd,t]; decide
  have g : gamma C=16 := by rw [gamma,branch]; decide
  rw [g,t,o] at eq
  have L := lambda_counts c
  rw [all_marked hr,Finset.card_univ,Fintype.card_fin] at L
  have a : ones Finset.univ c=44 := (norm_eq_sum c.val).symm.trans hw
  have le := ones_le (nonsing C) c
  rw [a] at L; omega

theorem no44_offrad_144 {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (branch : delta C=144) (small : (selected C).card≤15) (c:C) (nr : c∉radical C) : wt c.val≠44 := by
  intro w
  have nz : c≠0 := by rintro rfl; simp [wt] at w
  obtain ⟨j,hj⟩ := active_bit nz
  have eq := product_identity hk hf hi ev (by omega) c nr j hj
  have pos := product_nonneg hd ev c j hj
  have t : tval c.val=9 := by unfold tval; rw [show hammingNorm c.val=44 from w]; decide
  have o : bitOdd c.val=1 := by rw [bitOdd,t]; decide
  have g : gamma C=32 := by rw [gamma,branch]; decide
  rw [g,t,o] at eq; have le := lambda_le c; omega
end Binary57.Marks
