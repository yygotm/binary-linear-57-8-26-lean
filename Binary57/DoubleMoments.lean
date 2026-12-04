import Binary57.DoubleFamily
import Binary57.DoubleCensus
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 550000
variable {C : BinaryCode 57} {D : Chart C 4 4} {A : FiveFrame D} {v : Fin 5 → V} {d : V}
variable (G : A.Family v d)

theorem Family.root_moments (ne : d≠0) :
    (∑ u,(G.R.T u)^2)=20-G.R.width ∧ (∑ u,(G.R.T u)^3)=40-3*G.R.width := by
  apply bit_moments G.R ne
  · rcases G.R.width_cases ne with h|h|h|h
    · exact (G.R.root_two ne h.1 G.strong).1
    · exact (G.R.root_six ne h.1 G.strong).1
    · exact (G.R.root_eight ne h.1).1
    · have s := G.R.k_mass ne; rw [h.1] at s
      intro x; left
      have lo := G.R.k_nonneg x
      have one := Finset.single_le_sum (s:=Finset.univ) (fun a _ => G.R.k_nonneg a) (Finset.mem_univ x)
      omega
  · rcases G.R.width_cases ne with h|h|h|h
    · exact (G.R.root_two ne h.1 G.strong).2.1
    · exact (G.R.root_six ne h.1 G.strong).2
    · exact (G.R.root_eight ne h.1).2
    · have s := G.R.k_mass ne; rw [h.1] at s
      intro x hx
      have one := Finset.single_le_sum (s:=Finset.univ) (fun a _ => G.R.k_nonneg a) (Finset.mem_univ x)
      omega

theorem lifted_t (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96) (z u : V) :
    tval (A.liftAt v z u).val=2*A.liftedHeight v z u+1-(D.q z).val := by
  have h := D.fibre_height hk ev ell z (A.origin v z+u)
  change 4*height (A.liftAt v z u).val=(wt (A.liftAt v z u).val:ℤ)-28+2*(D.q z).val at h
  rw [A.lift_value]; unfold tval; change 4*height _=(hammingNorm _:ℤ)-28+_ at h; omega

theorem Family.moments (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (hf : full C)
    (hi : Function.Injective (column C)) (ell : delta C=96) (ne : d≠0)
    (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u) :
    (∑ z,∑ u,((G.N z).T u)^2)=214+G.R.width ∧
    2*((∑ z,∑ u,((G.N z).T u)^3)+3*Binary60.lines C Finset.univ)=1292+9*G.R.width := by
  let t (z u : V) := tval (A.liftAt v z u).val
  let ρ := ∑ j,v j
  let R := G.R.T
  have rho : R ρ=1 := by change G.R.T ρ=1; rw [G.root]; exact A.root_height v
  have rr (u : V) : t 0 u=2*R u+1-16*atom ρ u := by
    have h := lifted_t (A:=A) (v:=v) hk ev ell 0 u
    rw [D.q_zero,show (0:F).val=0 by decide] at h
    dsimp only [R,t]; rw [G.root]; unfold corrected; dsimp only [ρ]; simp only [Nat.cast_zero,sub_zero] at h; linarith only [h]
  have rp2 (u : V) : (t 0 u)^2=4*(R u)^2+4*R u+1+160*atom ρ u := by
    rw [rr]; by_cases e : u=ρ
    · rw [e,rho]; norm_num [atom]
    · simp [atom,e]; ring
  have rp3 (u : V) : (t 0 u)^3=8*(R u)^3+12*(R u)^2+6*R u+1-2224*atom ρ u := by
    rw [rr]; by_cases e : u=ρ
    · rw [e,rho]; norm_num [atom]
    · simp [atom,e]; ring
  have r2 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => rp2 u)
  have r3 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => rp3 u)
  have one : ∑ u,atom ρ u=1 := by simp [atom]
  have mass : ∑ u,R u=10 := G.R.total
  obtain ⟨rm2,rm3⟩ := G.root_moments ne
  change (∑ u,(R u)^2)=_ at rm2; change (∑ u,(R u)^3)=_ at rm3
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,one,mass,
    Finset.sum_const,Finset.card_univ,show Fintype.card V=16 by decide,nsmul_eq_mul,rm2,rm3] at r2 r3
  have pt (i : Fin 5) (u : V) : t (A.pt i).val u=1+2*(atom 0 u+atom d u) := by
    have q := (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt i).property).2).2
    have h := lifted_t (A:=A) (v:=v) hk ev ell (A.pt i).val u
    rw [q,show (0:F).val=0 by decide,A.lift_value] at h
    conv at h => rhs; rw [A.lift_point]
    change t (A.pt i).val u=2*D.fibreH (A.pt i).val (v i+u)+1-_ at h
    rw [rep] at h
    simp only [atom,add_left_cancel_iff,add_eq_left] at h ⊢
    omega
  have small := (by decide +kernel : ∀ d : V,d≠0 →
    (∑ u,(1+2*(atom 0 u+atom d u))^2)=32 ∧ (∑ u,(1+2*(atom 0 u+atom d u))^3)=68) d ne
  have sing2 (i : Fin 5) : (∑ u,(t (A.pt i).val u)^2)=32 := by simp only [pt,small.1]
  have sing3 (i : Fin 5) : (∑ u,(t (A.pt i).val u)^3)=68 := by simp only [pt,small.2]
  have node (z : edges D) (u : V) : t z.val u=2*(G.N z).T u := by
    have h := lifted_t (A:=A) (v:=v) hk ev ell z.val u
    have q := (Binary60.Low.bitCases _).resolve_left (Finset.mem_filter.mp z.property).2
    rw [q,show (1:F).val=1 by decide] at h
    rw [G.nod]; change t z.val u=_ at h; omega
  have transfer (n : Nat) (s : ℤ) (fact : ∀ z u,(t (z:edges D).val u)^n=s*((G.N z).T u)^n) :
      (∑ z∈edges D,∑ u,(t z u)^n)=s*∑ z,∑ u,((G.N z).T u)^n := by
    rw [←Finset.sum_coe_sort (edges D) (fun z => ∑ u,(t z u)^n)]
    simp only [fact,←Finset.mul_sum]
  obtain ⟨_,g2,g3⟩ := shifted_all hk hf hi ev
  rw [A.pair_all v (fun x => (tval x.val)^2),A.split_fibres (fun z => ∑ u,(t z u)^2),r2,
    transfer 2 4 (fun z u => by rw [node]; ring)] at g2
  rw [A.pair_all v (fun x => (tval x.val)^3),A.split_fibres (fun z => ∑ u,(t z u)^3),r3,
    transfer 3 8 (fun z u => by rw [node]; ring)] at g3
  simp only [sing2,sing3,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at g2 g3
  constructor <;> omega

end Binary57.FiveFrame
