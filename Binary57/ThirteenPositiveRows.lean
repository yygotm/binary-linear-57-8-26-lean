import Binary57.ThirteenFortyChart
import Binary57.ThirteenFortyRows
namespace Binary57.EightOdd.FortyChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
variable {C:BinaryCode 57} {D:Chart C 6 2} (H:FortyChart D)

noncomputable def positive : Finset (Word 6) :=
  (Finset.univ.filter (fun x:H.L=>H.Q x=1)).image (fun x=>H.E.symm x.val)

theorem in_positive (x:Word 6) :
    x∈H.positive ↔ ∃ a:H.L,H.E x=a.val ∧ H.Q a=1 := by
  simp only [positive,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,qa,ex⟩
    refine ⟨a,?_,qa⟩
    rw [←ex,H.E.apply_symm_apply]
  · rintro ⟨a,ex,qa⟩
    exact ⟨a,qa,ex ▸ H.E.symm_apply_apply x⟩

theorem positive_triangles :
    ∃ a b c d:Word 6,Disjoint (triangle a b) (triangle c d) ∧
      (triangle a b).card=3 ∧ (triangle c d).card=3 ∧ H.positive=triangle a b∪triangle c d := by
  let P:H.L→ₗ[F] Word 6:=H.E.symm.toLinearMap.comp H.L.subtype
  have pin:Function.Injective P:=H.E.symm.injective.comp Subtype.val_injective
  obtain ⟨a,b,c,d,sep,n,m,h⟩:=quadric_four_triangles H.dim H.Q H.q0 H.deg H.gauss
  have q1:(triangle a b).image P=triangle (P a) (P b):=triangle_image P a b
  have q2:(triangle c d).image P=triangle (P c) (P d):=triangle_image P c d
  refine ⟨P a,P b,P c,P d,?_,?_,?_,?_⟩
  · rw [←q1,←q2,Finset.disjoint_image pin]; exact sep
  · rw [←q1,Finset.card_image_of_injective _ pin]; exact n
  · rw [←q2,Finset.card_image_of_injective _ pin]; exact m
  · unfold positive
    rw [h,←q1,←q2,←Finset.image_union]; rfl

theorem model_eval_weight (x:Word 6):wt (H.T.eval (H.E x))=modelWeight x:=by
  unfold modelWeight
  rw [←H.eval]
  exact (permute_weight H.perm _).symm

theorem positive_contains_twos:pairRows H.m⊆H.positive := by
  intro x hx
  have cc:fixedCheck H.m x:=of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have m:H.E x∈H.L:=(H.checks x).mpr cc
  have w:modelWeight x=2:=(Finset.mem_filter.mp hx).2
  have nx:x≠0:=fun e=>by rw [e,show modelWeight 0=0 by decide] at w; contradiction
  let p:H.L:=⟨H.E x,m⟩
  have n:p.val≠0:=fun e=>nx (H.E.map_eq_zero_iff.mp e)
  have hw:wt (H.T.eval (H.E x))=2:=(H.model_eval_weight x).trans w
  have q:D.qBase (H.E x)=1:=by
    rw [H.q,chartBit,if_pos cc,add_zero]
    change halfBit (blockEmbed x)=1
    unfold halfBit
    change (((modelWeight x)/2:ℕ):F)=1
    rw [w]; decide
  have v:=H.inL p n
  change (wt (H.T.eval (H.E x)):ℤ)=4-4*(H.Q p).val+2*((D.qBase (H.E x)).val:ℤ)+4*D.planeMarkMass (H.E x) at v
  rw [hw,q,ZMod.val_one] at v
  have non:0≤D.planeMarkMass (H.E x):=Finset.sum_nonneg (fun i _=>by unfold atom; split <;> omega)
  have h:H.Q p=1:=(Binary60.Low.bitCases _).resolve_left (fun zero=>by rw [zero,ZMod.val_zero] at v; omega)
  exact (H.in_positive x).mpr ⟨p,rfl,h⟩

theorem positive_bit_count
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=13)
    (s:D.markSum=0) (w:mass (D.auxG 6)=40) :
    ∃ j:Fin 8,∀ i:Fin 8,
      let n:ℤ:=∑ x∈H.positive,((blockEmbed x i).val:ℤ)
      if i=j then n=0 ∨ n=4 else n=2 := by
  obtain ⟨j,hj⟩:=H.exceptional
  refine ⟨H.perm.symm j,fun i=>?_⟩
  dsimp only
  let k:=H.perm i
  have law (x:H.L):blockEmbed (H.E.symm x.val) i=H.T.eval x.val k := by
    have eq:=congrFun (H.eval (H.E.symm x.val)) i
    rw [H.E.apply_symm_apply] at eq
    exact eq.symm
  have e: (∑ x∈H.positive,((blockEmbed x i).val:ℤ))=
      ∑ a:H.L,if H.Q a=1 then ((H.T.eval a.val k).val:ℤ) else 0 := by
    unfold positive
    have inj:Function.Injective (fun a:H.L=>H.E.symm a.val):=H.E.symm.injective.comp Subtype.val_injective
    rw [Finset.sum_image inj.injOn]
    simp only [law,Finset.sum_filter]
  rw [e]
  have yes:=D.thirteen_positive_incidences hk ev hf br hr m s w H.T H.L H.Q H.dim H.q0 H.gauss H.inL H.outL k
  dsimp only at yes
  by_cases eq:i=H.perm.symm j
  · have hj':k=j:=by unfold k; rw [eq,H.perm.apply_symm_apply]
    rw [if_pos eq]
    by_cases active:∃ a:H.L,H.T.eval a.val k=1
    · have e:=yes.1 active
      have h1:D.auxG 6 (H.T.point k)=1:=(hj k).trans (if_pos hj')
      rw [h1,show 3+sign ((1:F)+1)=4 by decide] at e
      exact Or.inr e
    · exact Or.inl (yes.2 active).1
  · have hn:k≠j:=fun h=>eq (H.perm.eq_symm_apply.mpr h)
    rw [if_neg eq]
    have h0:D.auxG 6 (H.T.point k)=0:=by rw [hj,if_neg hn]
    have active:∃ a:H.L,H.T.eval a.val k=1 := by
      by_contra a
      exact zero_ne_one (h0.symm.trans (yes.2 a).2)
    exact (yes.1 active).trans (by rw [h0]; decide)

end Binary57.EightOdd.FortyChart
