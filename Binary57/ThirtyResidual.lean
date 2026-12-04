import Binary57.ThirtyCounts
import Binary57.ThirtySpectrum
import Binary57.ShortenedSites
namespace Binary57.Thirty
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem has_thirty {C : BinaryCode 30} (hk : rank C=6) (hd : HasMinDistanceAtLeast C 14)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) : ∃ c:C,wt c.val=30 := by
  by_contra! absent
  let e : V ≃ₗ[F] C := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show Module.finrank F V=Module.finrank F C by rw [Module.finrank_fin_fun]; exact hk.symm)).some
  let W (x:V) := wt (e x).val
  let q (x:V) := halfBit (e x).val
  let P := Finset.univ.filter (fun x:V => W x=20)
  have deg : degreeLE 2 q := by
    change degreeLE 2 ((fun y:C => halfBit y.val) ∘ e.toLinearMap.toAddMonoidHom)
    exact degree_precomp 2 _ _ (halfWeight_degree C ev)
  have W0 : W 0=0 := by simp [W,wt]
  have q0 : q 0=0 := by simp [q,halfBit]
  have choices (x:V) : x=0 ∨ W x=14 ∨ W x=16 ∨ W x=20 := by
    by_cases z : x=0
    · exact Or.inl z
    have neq : W x≠0 := fun h => z (e.map_eq_zero_iff.mp (Subtype.ext (hammingNorm_eq_zero.mp h)))
    have op := weight_options hk hd ev (e x)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at op
    have no := high_excluded hk hd ev (e x)
    have last := absent (e x); change wt (e x).val≠0 at neq
    dsimp only [W]; exact Or.inr (by rcases op with h|h|h|h|h|h|h
                                     · exact (neq h).elim
                                     · exact Or.inl h
                                     · exact Or.inr (Or.inl h)
                                     · exact Or.inr (Or.inr h)
                                     · exact (no (Or.inl h)).elim
                                     · exact (no (Or.inr h)).elim
                                     · exact (last h).elim)
  have member (x:V) : x∈P ↔ W x=20 := by simp [P]
  have qW (x:V) : q x=((W x/2:ℕ):F) := rfl
  have point (x:V) : (wt (e x).val:ℤ)=15+sign (q x)+4*indicator P x-16*spike x := by
    change (W x:ℤ)=_
    rw [qW]; simp only [indicator,member,spike]
    rcases choices x with z|u|u|u
    · subst x; rw [W0]; decide
    all_goals have ne : x≠0 := fun a => by rw [a,W0] at u; contradiction
    all_goals rw [u,if_neg ne]; decide
  have pol (x:V) : excess (e x).val=224*spike x+24*indicator P x := by
    change ((W x:ℤ)-14)*(W x-16)=_
    simp only [indicator,member,spike]
    rcases choices x with z|u|u|u
    · subst x; rw [W0]; decide
    all_goals have ne : x≠0 := fun a => by rw [a,W0] at u; contradiction
    all_goals rw [u,if_neg ne]; decide
  have pc : (∑ x,indicator P x)=(P.card:ℤ) := by simp [indicator]
  have sp : (∑ x:V,spike x)=1 := by simp [spike]
  have poly := Equiv.sum_comp e.toEquiv (fun y:C => excess y.val)
  change (∑ x:V,excess (e x).val)=_ at poly
  simp_rw [pol] at poly
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sp,pc,excess_total hk] at poly
  have first := first_moment hf
  rw [show Module.finrank F C=6 from hk] at first
  have ws := Equiv.sum_comp e.toEquiv (fun y:C => (wt y.val:ℤ))
  change (∑ x:V,(W x:ℤ))=∑ y:C,(hammingNorm y.val:ℤ) at ws
  rw [←ws] at first
  norm_num1 at first
  have lower (x:V) : (if x=0 then (0:ℤ) else 14)+6*indicator P x≤W x := by
    simp only [indicator,member]
    rcases choices x with z|u|u|u
    · subst x; rw [W0]; decide
    all_goals rw [u]; norm_num <;> split <;> decide
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => lower x)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,pc] at le
  have constant : (∑ x:V,if x=0 then (0:ℤ) else 14)=882 := by
    have ne : Finset.univ.filter (fun x:V => x≠0)=Finset.univ.erase 0 := by ext; simp
    simp [Finset.sum_ite,ne,Finset.card_erase_of_mem,show Fintype.card V=64 by decide]
  rw [constant] at le
  have dp : 0≤dup C Finset.univ := Int.natCast_nonneg _
  have bound : 882+6*(P.card:ℤ)≤960 := by linarith only [le,first]
  have small : P.card≤13 := by omega
  have sz : P.card=8 ∨ P.card=12 := by omega
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => point x)
  change (∑ x:V,(W x:ℤ))=_ at s
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,show Fintype.card V=64 by decide,nsmul_eq_mul,sp,pc] at s
  apply fourier_exclusion e q deg P point
  rcases sz with a|a
  · left; exact ⟨a,by omega⟩
  · right; exact ⟨a,by omega⟩

theorem effective_all_one {n} {C : BinaryCode n} (k : rank C=6) (d : HasMinDistanceAtLeast C 14)
    (ev : ∀ x:C,2∣wt x.val) (eff : effective C=30) : ∃ x:C,wt x.val=30 := by
  let E := (compressMap C).range
  have ke : rank E=6 := (LinearMap.finrank_range_of_inj (compress_injective C)).trans k
  have par (y:E) : 2∣wt y.val := by
    obtain ⟨t,eq⟩ := y.property
    change 2∣hammingNorm y.val; rw [←eq,compress_weight]; exact ev t
  have result (l : ℕ) (eq:l=30) (T:BinaryCode l) (k':rank T=6) (d':HasMinDistanceAtLeast T 14)
      (v:∀ x:T,2∣wt x.val) (f:full T) : ∃ x:T,wt x.val=30 := by
    subst l; exact has_thirty k' d' v f
  obtain ⟨y,w⟩ := result _ eff E ke (compress_distance d) par (compress_full C)
  obtain ⟨x,h⟩ := y.property
  exact ⟨x,by change hammingNorm y.val=30 at w; rwa [←h,compress_weight] at w⟩

end Binary57.Thirty
