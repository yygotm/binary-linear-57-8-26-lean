import Binary57.BalancedChart
import Binary57.LinesBound

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 4096

abbrev r01 : Word 2 := ![0,1]
abbrev r10 : Word 2 := ![1,0]
abbrev r11 : Word 2 := ![1,1]

theorem sum_four {A : Type*} [AddCommMonoid A] (v : Word 2 → A) :
    ∑ u,v u = v 0 + v r01 + v r10 + v r11 := by
  rw [show (Finset.univ : Finset (Word 2))={0,r01,r10,r11} by decide]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  abel

namespace BalancedChart
variable {C : BinaryCode 57} (D : BalancedChart C)

noncomputable def m := (D.group 0).card
noncomputable def a (z : Word 6) : ℕ := ∑ i ∈ D.group 0, (D.phase i z).val
def T (z : Word 6) (u : Word 2) := height (D.word z u).val
def Q (z : Word 6) (u : Word 2) := halfBit (D.word z u).val
def W (z : Word 6) (u : Word 2) := wt (D.word z u).val

theorem q_slice (ev : ∀ x : C,2 ∣ wt x.val) (z : Word 6) (u : Word 2) :
    D.Q z u=D.Q z 0+u 0 := by
  have h := map_add D.coords (z,(0:Word 2)) ((0:Word 6),u)
  change D.coords (z+0,0+u)=_ at h
  simp only [add_zero,zero_add] at h
  unfold Q Chart.word
  rw [h,halfBit_add ev,D.root u (D.coords (z,0)),add_zero,D.eta]

theorem a_zero : D.a 0=0 := by simp [a]

theorem a_le (z : Word 6) : D.a z ≤ D.m := by
  have ub := Finset.sum_le_sum (s:=D.group 0) (fun i _ =>
    show (D.phase i z).val≤1 from Nat.le_of_lt_succ (D.phase i z).val_lt)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at ub
  unfold a m
  exact_mod_cast ub

theorem sum_weights (z : Word 6) : ∑ u,(D.W z u : ℤ)=114-2*D.m+4*D.a z := by
  have h := D.weight_char 0 z
  have sg (v : F) : sign v=1-2*(v.val:ℤ) := (by decide : ∀ y : F,sign y=1-2*(y.val:ℤ)) v
  have e : D.signedGroup 0 z = (D.m:ℤ)-2*(D.a z:ℤ) := by
    simp only [Chart.signedGroup,sg,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,mul_one,m,a,Nat.cast_sum]
  simp only [AddMonoidHom.zero_apply,show sign 0=1 by decide,mul_one,ite_true,e] at h
  change 2*(∑ u,(D.W z u:ℤ))=(57:ℤ)*2^2-2^2*((D.m:ℤ)-2*(D.a z:ℤ)) at h
  norm_num1 at h
  omega

theorem sum_heights (ev : ∀ x : C,2 ∣ wt x.val) (z : Word 6) :
    2*(∑ u,D.T z u) = 2*(D.a z:ℤ)+3-D.m := by
  have qsum : (∑ u : Word 2,((D.Q z u).val:ℤ))=2 := by
    rw [sum_four]
    rw [D.q_slice ev z 0,D.q_slice ev z r01,D.q_slice ev z r10,D.q_slice ev z r11]
    exact (by decide : ∀ b : F, (((b+(0:Word 2) 0).val:ℤ)+(b+r01 0).val+
      (b+r10 0).val+(b+r11 0).val)=2) _
  have he (u : Word 2) : 4*D.T z u=(D.W z u : ℤ)-28+2*(D.Q z u).val := four_height (ev (D.word z u))
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => he u)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,show Fintype.card (Word 2)=4 by decide,nsmul_eq_mul,qsum,sum_weights] at h
  norm_num1 at h
  omega

theorem constant_parity (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128)
    (z : Word 6) (u : Word 2) : D.T z u%2=D.T z 0%2 := by
  have p := radical_period hk hd ev top balanced (D.root u) (D.word z 0)
  apply (ZMod.intCast_eq_intCast_iff' (D.T z u) (D.T z 0) 2).mp
  have h := map_add D.coords (z,(0:Word 2)) ((0:Word 6),u)
  change D.coords (z+0,0+u)=_ at h
  simp only [add_zero,zero_add] at h
  change heightParity (D.coords (z,u)).val=_
  rw [h]; exact p

theorem nonzero_heights (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2 ∣ wt x.val)
    (top : ∀ x : C,wt x.val≤48) {z : Word 6} (hz : z≠0) (u : Word 2) :
    0 ≤ D.T z u ∧ D.T z u ≤ 5 := by
  have hn : (D.word z u).val≠0 := by
    intro h
    have e := D.coords.map_eq_zero_iff.mp (show D.coords (z,u)=0 from Subtype.ext h)
    exact hz (congrArg Prod.fst e)
  have le := hd _ (D.word z u).property hn
  have ub := top (D.word z u)
  have he := four_height (ev (D.word z u))
  have t := (halfBit (D.word z u).val).val_lt
  change (halfBit (D.word z u).val).val<2 at t
  change hammingNorm (D.word z u).val≤48 at ub
  unfold T; omega

theorem sum_parity (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128) :
    D.m%4=3 ∧ ∀ z,2 ∣ D.a z := by
  have div (z : Word 6) : 2 ∣ ∑ u,D.T z u := by
    rw [sum_four]
    have h := D.constant_parity hk hd ev top balanced z
    have b := h r01; have c := h r10; have d := h r11
    omega
  have zero := D.sum_heights ev 0
  rw [D.a_zero] at zero
  have h0 := div 0
  have m3 : D.m%4=3 := by omega
  refine ⟨m3,fun z => ?_⟩
  have hs := D.sum_heights ev z
  have he := div z
  omega

end BalancedChart
end Binary57
