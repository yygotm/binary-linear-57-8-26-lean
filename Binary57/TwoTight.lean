import Binary57.BalancedSeven
import Binary57.TwoEnergy

namespace Binary57.BalancedChart
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {C : BinaryCode 57} (D : BalancedChart C)

def cap (j : ℕ) : ℤ := if j=4 then 0 else if j=6 then 32 else if j=8 then 128 else 160

theorem row_cap (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (bal : delta C=128)
    (m : D.m=11) {z : Word 6} (nz : z∈Nz) :
    D.energy z ≤ cap (D.a z)-128*(D.T z 0%2) := by
  have neg := (Finset.mem_erase.mp nz).1
  have h (u : Word 2) := D.nonzero_heights hd ev top neg u
  have par := D.constant_parity hk hd ev top bal z
  have all (a : ℤ) (ha : a ∈ [D.T z 0,D.T z r01,D.T z r10,D.T z r11]) :
      0≤a ∧ a≤5 ∧ a%2=D.T z 0%2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> exact ⟨(h _).1,(h _).2,par _⟩
  have sum := D.heights_sum4 ev z
  obtain ⟨a,b,c⟩ := D.a_bounds hk hd ev top bal nz
  have val : D.a z=4 ∨ D.a z=6 ∨ D.a z=8 ∨ D.a z=10 := by omega
  have e := D.energy_two ev z
  change D.energy z=_ at e
  rw [e]
  have scalar := scalar_energy _ _ _ _ _ ((D.a z:ℤ)-4) all (by omega) (by omega)
  rcases val with v|v|v|v <;> rw [v] at scalar ⊢ <;> norm_num [cap] at scalar ⊢ <;> exact scalar

theorem eleven_tight (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (top : ∀ x : C,wt x.val≤48) (bal : delta C=128) (dim : Module.finrank F (radical C)=2)
    (m : D.m=11) :
    D.A 10=0 ∧ D.oddFibres.card=7 ∧
    ∀ z ∈ Nz,D.energy z = cap (D.a z)-128*(D.T z 0%2) := by
  obtain ⟨_,_,_,n,mu,_⟩ := D.eleven_baseline hk hd ev top bal dim m
  have sn := D.square_off_zero hi nuChar
  have sm := D.square_off_zero hi muChar
  change (∑ z ∈ Nz,_) = _ at sn sm
  rw [n] at sn; rw [mu] at sm
  have energySum : (∑ z ∈ Nz,D.energy z)=1536 := by
    unfold energy; rw [Finset.sum_add_distrib,sn,sm]; norm_num
  have count := D.eleven_counts hk hd ev hf hi top bal m
  have covers (z : Word 6) (hz : z∈Nz) : D.a z ∈ ({4,6,8,10} : Finset ℕ) := by
    have := D.a_bounds hk hd ev top bal hz
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have sumcap := D.by_a covers cap
  norm_num [cap] at sumcap
  change (∑ z ∈ Nz,cap (D.a z))=_ at sumcap
  have sumBit : (∑ z ∈ Nz,D.T z 0%2)=(D.oddFibres.card:ℤ) := by
    unfold oddFibres
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> omega
  let diff := fun z => cap (D.a z)-128*(D.T z 0%2)-D.energy z
  have nonneg (z : Word 6) (hz : z∈Nz) : 0≤diff z :=
    sub_nonneg.mpr (D.row_cap hk hd ev top bal m hz)
  have pos := Finset.sum_nonneg nonneg
  have zero : (∑ z ∈ Nz,diff z)=896-128*D.A 10-128*D.oddFibres.card := by
    dsimp only [diff]; rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sumBit,energySum,sumcap]
    omega
  have odd := D.odd_bound ev dim
  have non : 0≤D.A 10 := Int.natCast_nonneg _
  have no : D.A 10=0 := by omega
  have seven : D.oddFibres.card=7 := by omega
  have eq0 : (∑ z ∈ Nz,diff z)=0 := by omega
  refine ⟨no,seven,fun z hz => ?_⟩
  have eq := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp eq0 z hz
  dsimp only [diff] at eq; omega

end Binary57.BalancedChart
