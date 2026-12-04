import Binary57.FrameSeven
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

def baseline (ρ ξ : Word 4) : ℕ := if ξ=0 then 0 else if dot ρ ξ=0 then 3 else 1
theorem base_total : ∀ ρ : Word 4,(∑ ξ,baseline ρ ξ)=if ρ=0 then 45 else 29 := by decide +kernel
theorem base_word : ∀ ρ u : Word 4,u≠0 →
    (∑ ξ,baseline ρ ξ*(dot u ξ).val)=if ρ=0 then 24 else if ρ=u then 8 else 16 := by decide +kernel

include A in
theorem seven_triples (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val)
    (ell : delta C=96) (m : (D.group 0).card=0) (v : Fin 5 → Word 4)
    (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i) u) :
    (∑ i,v i)≠0 ∧ ∀ ξ : Word 4,ξ≠0 → dot (∑ i,v i) ξ=0 → (D.group (dotHom ξ)).card=3 := by
  let ρ := ∑ i,v i
  let M := fun ξ => (D.group (dotHom ξ)).card
  let extra := Finset.univ.filter (fun ξ => baseline ρ ξ<M ξ)
  have at0 : M 0=0 := by dsimp only [M]; rw [(dotHom_eq_zero _).mpr rfl]; exact m
  have member (ξ) : ξ∈extra ↔ baseline ρ ξ<M ξ := by
    change ξ∈Finset.univ.filter (fun t => baseline ρ t<M t) ↔ _; simp

  have decomposition (ξ : Word 4) : M ξ=baseline ρ ξ+4*(if ξ∈extra then 1 else 0) := by
    rw [if_congr (member ξ) rfl rfl]
    by_cases nz : ξ=0
    · subst ξ; simp [baseline,at0]
    have congr := (A.type_congruences v 0 (by simpa using rep) hk ev ell ξ nz).1
      (by simp [dot])
    have cap := D.frequency_cap hk hd ev ell ξ nz
    change M ξ≤8 at cap; change M ξ%4=(if dot ρ ξ=0 then 3 else 1) at congr
    simp only [baseline,if_neg nz]
    by_cases e : dot ρ ξ=0 <;> simp [e] at congr ⊢ <;> split_ifs <;> omega
  have number := Finset.sum_congr (s₁:=Finset.univ) rfl (fun ξ _ => decomposition ξ)
  change (∑ ξ,M ξ)=_ at number
  rw [D.group_total,Finset.sum_add_distrib,←Finset.mul_sum,base_total] at number
  simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter] at number
  have num : 57=(if ρ=0 then 45 else 29)+4*extra.card := by exact_mod_cast number
  let V : Word 4 →ₗ[F] (extra → F) := LinearMap.pi (fun ξ => Binary60.dotLin ξ.val)
  have root (u : Word 4) (nu : u≠0) : 28≤wt (D.word 0 u).val :=
    D.singular_low hk hd ev ell D.q_zero (fun e => nu (congrArg Prod.snd e))
  have weight (u : Word 4) (nu : u≠0) : wt (D.word 0 u).val=
      (if ρ=0 then 24 else if ρ=u then 8 else 16)+4*hammingNorm (V u) := by
    rw [D.root_weight_sum]
    change (∑ ξ,M ξ*(dot u ξ).val)=_
    simp_rw [decomposition,add_mul]
    rw [Finset.sum_add_distrib,base_word _ _ nu]
    have ew : hammingNorm (V u) = ∑ ξ∈extra,(dot u ξ).val := by
      rw [hammingNorm,Finset.card_filter,←Finset.sum_coe_sort extra (fun ξ : Word 4 => (dot u ξ).val)]
      apply Finset.sum_congr rfl; intro ξ _
      exact (by decide : ∀ t : F,(if t≠0 then 1 else 0)=t.val) _
    rw [ew,Finset.mul_sum,Finset.sum_filter]
    apply congrArg (fun t : ℕ => (if ρ=0 then 24 else if ρ=u then 8 else 16)+t)
    apply Finset.sum_congr rfl; intro ξ _
    by_cases ob : ξ∈extra
    · simp [ob,(member ξ).mp ob]
    · have small : ¬baseline ρ ξ<M ξ := fun h => ob ((member ξ).mpr h)
      simp [ob,small]
  have inject : Function.Injective V := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro u hu; by_contra nz
    have e := weight u nz; rw [hu,hammingNorm_zero] at e
    have := root u nz; split_ifs at e <;> omega
  have capacity := Fintype.card_le_of_injective V inject
  simp only [Fintype.card_fun,Fintype.card_coe,show Fintype.card F=2 by decide,
    show Fintype.card (Word 4)=16 by decide] at capacity
  have rne : ρ≠0 := by
    intro e; rw [if_pos e] at num
    have h : extra.card=3 := by omega
    rw [h] at capacity; omega
  rw [if_neg rne] at num
  have seven : Fintype.card extra=7 := by rw [Fintype.card_coe]; omega
  have dim : Module.finrank F V.range=4 := (LinearMap.finrank_range_of_inj inject).trans (Module.finrank_fin_fun F)
  have dist (x) (hx : x∈V.range) (ne : x≠0) : 3≤hammingNorm x := by
    obtain ⟨u,rfl⟩ := hx
    have nu : u≠0 := fun z => ne (z ▸ V.map_zero)
    have e := weight u nu; rw [if_neg rne] at e
    have := root u nu; split_ifs at e <;> omega
  have far : 5≤hammingNorm (V ρ) := by
    have e := weight ρ rne; rw [if_neg rne,if_pos rfl] at e; have := root ρ rne; omega
  have all := far_seven V.range seven dim dist ⟨ρ,rfl⟩ far
  refine ⟨rne,fun ξ nz zero => ?_⟩
  have ne : ξ∉extra := by
    intro mem; have h := all ⟨ξ,mem⟩; change dot ρ ξ=1 at h; exact zero_ne_one (zero.symm.trans h)
  change dot ρ ξ=0 at zero
  have h := decomposition ξ
  simpa only [baseline,if_neg nz,if_pos zero,if_neg ne,mul_zero,add_zero] using h

end Binary57.FiveFrame
