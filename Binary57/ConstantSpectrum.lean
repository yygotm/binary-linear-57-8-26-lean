import Binary57.TwoCounts
namespace Binary57.BalancedChart
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {C : BinaryCode 57} (D : BalancedChart C)

noncomputable def Nz := (Finset.univ : Finset (Word 6)).erase 0
noncomputable def A (v : ℕ) : ℤ := (Nz.filter (fun z => D.a z=v)).card

theorem nonzero_sum (g : Word 6 → ℤ) : (∑ z ∈ Nz,g z) + g 0 = ∑ z,g z :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)

theorem a_moments (hf : full C) (hi : Function.Injective (column C)) :
    (∑ z ∈ Nz,(D.a z:ℤ))=32*D.m ∧ (∑ z ∈ Nz,(D.a z:ℤ)^2)=16*(D.m:ℤ)*(D.m+1) := by
  let f := D.signedGroup 0
  have phase (i : Fin 57) (im : i ∈ D.group 0) : D.phase i ≠ 0 := by
    intro e
    apply hf i; apply AddMonoidHom.ext
    intro y; obtain ⟨⟨z,u⟩,rfl⟩ := D.coords.surjective y
    change (D.word z u).val i=0
    rw [D.eval,e,(Finset.mem_filter.mp im).2]; rfl
  have zero : (∑ z,f z)=0 := by
    dsimp only [f,Chart.signedGroup]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun i hi => (char_sum (D.phase i)).trans (if_neg (phase i hi)))
  have eq (z : Word 6) : f z=(D.m:ℤ)-2*(D.a z:ℤ) := by
    have sg (v : F) : sign v=1-2*(v.val:ℤ) := (by decide : ∀ y : F,sign y=1-2*(y.val:ℤ)) v
    simp only [f,Chart.signedGroup,sg,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul,mul_one,m,a,Nat.cast_sum]
  obtain ⟨s1,s2,_⟩ := Binary60.shift_power Finset.univ f (fun z => (D.a z:ℤ)) D.m 2 eq
  have p := D.signed_power hi 0
  change (∑ z,(f z)^2)=(2:ℤ)^6*D.m at p
  rw [zero] at s1
  rw [p] at s2
  simp only [Finset.card_univ,show Fintype.card (Word 6)=64 by decide] at s1 s2
  norm_num1 at s1 s2
  have c1 := nonzero_sum (fun z => (D.a z:ℤ))
  have c2 := nonzero_sum (fun z => (D.a z:ℤ)^2)
  simp only [D.a_zero,Nat.cast_zero,zero_pow (by decide : 2≠0),add_zero] at c1 c2
  rw [← c1] at s1 s2
  rw [← c2] at s2
  constructor
  · linarith only [s1]
  · have h : (∑ z ∈ Nz,(D.a z:ℤ))=32*D.m := by linarith only [s1]
    rw [h] at s2
    nlinarith only [s2]

theorem by_a {S : Finset ℕ} (covers : ∀ z ∈ Nz,D.a z ∈ S) (g : ℕ → ℤ) :
    (∑ z ∈ Nz,g (D.a z))=∑ v ∈ S,D.A v*g v := by
  have h := Finset.sum_fiberwise_of_maps_to' covers g
  simpa only [A,Finset.sum_const,nsmul_eq_mul] using h.symm

theorem a_bounds (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128)
    {z : Word 6} (hz : z ∈ Nz) :
    2 ∣ D.a z ∧ D.a z ≤ D.m ∧ (D.m:ℤ)-3 ≤ 2*(D.a z:ℤ) := by
  have h := D.sum_heights ev z
  have ge := Finset.sum_nonneg (s:=Finset.univ) (fun u _ => (D.nonzero_heights hd ev top (Finset.mem_erase.mp hz).1 u).1)
  exact ⟨(D.sum_parity hk hd ev top balanced).2 _,D.a_le _,by omega⟩

theorem seven_counts (D : BalancedChart C) (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128) (m7 : D.m=7) :
    D.A 2=21 ∧ D.A 4=35 ∧ D.A 6=7 := by
  have co (z : Word 6) (hz : z ∈ Nz) : D.a z ∈ ({2,4,6} : Finset ℕ) := by
    obtain ⟨a,b,c⟩ := D.a_bounds hk hd ev top balanced hz
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have c := D.by_a co (fun _ => 1)
  have p := D.by_a co (fun j => (j:ℤ))
  have q := D.by_a co (fun j => (j:ℤ)^2)
  obtain ⟨s1,s2⟩ := D.a_moments hf hi
  rw [s1,m7] at p; rw [s2,m7] at q
  norm_num [Nz,Finset.card_erase_of_mem,show Fintype.card (Word 6)=64 by decide] at c
  norm_num at p q
  omega

theorem eleven_counts (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128) (m11 : D.m=11) :
    D.A 4=26-D.A 10 ∧ D.A 6=24+3*D.A 10 ∧ D.A 8=13-3*D.A 10 := by
  have co (z : Word 6) (hz : z ∈ Nz) : D.a z ∈ ({4,6,8,10} : Finset ℕ) := by
    obtain ⟨a,b,c⟩ := D.a_bounds hk hd ev top balanced hz
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have c := D.by_a co (fun _ => 1)
  have p := D.by_a co (fun j => (j:ℤ))
  have q := D.by_a co (fun j => (j:ℤ)^2)
  obtain ⟨s1,s2⟩ := D.a_moments hf hi
  rw [s1,m11] at p; rw [s2,m11] at q
  norm_num [Nz,Finset.card_erase_of_mem,show Fintype.card (Word 6)=64 by decide] at c
  norm_num at p q
  omega

end Binary57.BalancedChart
