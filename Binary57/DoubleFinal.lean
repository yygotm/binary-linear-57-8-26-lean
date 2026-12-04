import Binary57.DoubleRows
import Binary57.DoubleLinear
import Binary57.DoubleMoments
import Binary57.StageThreeBounds
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
variable {C : BinaryCode 57} {D : Chart C 4 4} {A : FiveFrame D} {v : Fin 5 → V} {d : V}

theorem Family.impossible (G : A.Family v d) (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=96) (ne : d≠0)
    (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u) : False := by
  let S := ∑ y,(G.N y).Freq
  let n := (activeLayers G.N).card
  let b := (large G.N).card
  have ten : Fintype.card (edges D)=10 := (Fintype.card_coe _).trans A.ten_edges
  have wcase : (G.R.width:ℤ)=2 ∨ (G.R.width:ℤ)=6 ∨ (G.R.width:ℤ)=8 ∨ (G.R.width:ℤ)=10 := by
    rcases G.R.width_cases ne with h|h|h|h <;> omega
  obtain ⟨m2,m3⟩ := G.moments hk ev hf hi ell ne rep
  have high (y : edges D) (u : V) (h : 4≤(G.N y).T u) : 26≤Binary60.lines C Finset.univ := by
    have top := G.top y u
    rw [G.nod,A.lift_value] at h top
    have vq := (Binary60.Low.bitCases _).resolve_left (Finset.mem_filter.mp y.property).2
    have form := D.fibre_height hk ev ell y.val (A.origin v y.val+u)
    change 4*height (A.liftAt v y.val u).val=(wt (A.liftAt v y.val u).val:ℤ)-28+2*(D.q y.val).val at form
    rw [vq,show (1:F).val=1 by decide] at form
    exact high_lines hk hd hf hi ev ell (A.liftAt v y.val u) (by omega)
  obtain ⟨big,upper⟩ := census G.N ne ten G.top _ _ wcase m2 m3 high
  change b≤2 at big; change S+n≤24 at upper
  have e := G.total_energy hk ev ell ne hi rep
  rw [←Nat.cast_sum] at e
  change 4*(S:ℤ)=_ at e
  rcases G.R.width_cases ne with h|h|h|h
  · obtain ⟨nil,fq⟩ := G.row_two ne h.1
    rw [nil,fq] at e
    have lower : 4≤n := G.linear_four ne h.2.1 h.2.2
    omega
  · have fq := G.R.nolinear ne h.2.1 h.2.2.1
    rw [G.sum_zero fq,fq] at e
    have lower : 3≤n := G.linear_three h.2.1
    omega
  · let l := G.R.l
    let ρ := ∑ i,v i
    have nz : l≠0 := fun eq => h.2 (by change dot d l=0; simp [eq,dot])
    have lower : 3≤n := G.linear_three nz
    have fq : G.R.Freq=1 := by rw [Layer.Freq,(G.R.unique_linear ne h.2).1,Finset.card_singleton]
    rw [G.sum_eight ne h.2,fq] at e
    have ww := (G.R.unique_linear ne h.2).2
    have sign1 := (by decide : ∀ x:F,sign x=1 ∨ sign x= -1) G.R.c
    have sig := (by decide : ∀ x:F,sign x=1 ∨ sign x= -1) (dot l ρ)
    change 4*(S:ℤ)=96-walsh G.R.T l*sign (dot l ρ)-4*(1:ℕ) at e
    have plus : walsh G.R.T l*sign (dot l ρ)=8 := by
      change walsh G.R.T l= -8*sign G.R.c at ww
      rcases sig with s|s <;> rcases sign1 with a|a <;> rw [a] at ww <;> rw [ww,s] at e ⊢ <;> omega
    rw [plus] at e
    have three : n=3 := by omega
    have mass := A.root_coefficient hk ev ell v l nz; rw [←G.root] at mass
    change walsh G.R.T l=2*(4-((D.group (dotHom l)).card:ℤ))*sign (dot l ρ) at mass
    have empty : (D.group (dotHom l)).card=0 := by rcases sig with s|s <;> rw [s] at mass plus <;> omega
    have fe := G.fibre_energy hk ev ell hi rep l h.2
    rw [empty] at fe
    have zero : (Finset.univ.filter (fun y : edges D => l∈(G.N y).active)).card=0 := by omega
    have allzero (y : edges D) (ln : (G.N y).l≠0) : (G.N y).Freq=0 := by
      apply G.only_frequency ne y ln; intro mem
      have same := G.equal_three three y ln
      have hit : y∈Finset.univ.filter (fun z : edges D => l∈(G.N z).active) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change G.R.l∈_; rwa [←same]⟩
      rw [Finset.card_eq_zero.mp zero] at hit; exact Finset.notMem_empty _ hit
    have row (y : edges D) : (G.N y).Freq+2*(if (G.N y).l≠0 then 1 else 0)≤
        2+2*(if 2<(G.N y).Freq then 1 else 0) := by
      have bound := ((G.N y).local_budget ne (G.top y)).1
      by_cases k : (G.N y).l≠0
      · simp [k,allzero y k]
      · simp only [if_neg k,mul_zero,add_zero]; split_ifs <;> omega
    have q := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => row y)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,Finset.card_univ,ten,nsmul_eq_mul,mul_one] at q
    change S+2*n≤10*2+2*b at q
    omega
  · have fq := G.R.nolinear ne h.2.1 h.2.2.1
    rw [G.sum_zero fq,fq] at e
    have lower : 3≤n := G.linear_three h.2.1
    omega
end Binary57.FiveFrame

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem elliptic_impossible {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C)) : delta C≠96 := by
  intro ell
  obtain ⟨D,A,m,v,d,ne,rep,aff⟩ := elliptic_pairs hk hd ev hf hi ell
  obtain ⟨G⟩ := A.family hk hd ev ell m (weight_le_fortyeight hk hd hf hi ev) v d rep aff
  exact G.impossible hk hd ev hf hi ell ne rep

 
theorem stageThree (d26 : Binary58.NoCode 55 7 26) :
    (∃ C : BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E : BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x : E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧
      (let r := Module.finrank F (radical E)
       (delta E=112 ∧ r=2) ∨ (delta E=120 ∧ r=0) ∨ (delta E=136 ∧ r=0) ∨ (delta E=144 ∧ r=2)) ∧
      (∀ x : E,wt x.val≤44) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro ex
    obtain ⟨E,k,hd,ev,hf,hi,br,top,lines,_⟩ := (stageThreeBounds d26).mp ex
    have no := elliptic_impossible k hd ev hf hi
    refine ⟨E,k,hd,ev,hf,hi,?_,top,lines⟩; exact br.resolve_left (fun pair => no pair.1)
  · rintro ⟨E,k,hd,_⟩; exact ⟨E,k,hd⟩
end Binary57
