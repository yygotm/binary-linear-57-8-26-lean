import Binary57.RootGoodBounds
import Binary57.Supports
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (bitCases mulDeg addDeg constDeg)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
variable {C : BinaryCode 57} (D : Chart C 6 2)

structure Single (D : Chart C 6 2) where
  p : Fin 57
  group_eq : D.group 0={p}
  section5 : Word 5 →ₗ[F] Word 6
  inj : Function.Injective section5
  onto : section5.range=(D.phaseLin p).ker

theorem single_of_size (hf : full C) (one : D.nConst=1) : Nonempty (Single D) := by
  obtain ⟨p,sp⟩ := Finset.card_eq_one.mp one
  have m : p∈D.group 0 := by rw [sp]; simp
  have rest := (Finset.mem_filter.mp m).2
  let L := D.phaseLin p
  have ne : L≠0 := by
    intro z; apply hf p; apply AddMonoidHom.ext; intro x
    obtain ⟨⟨v,u⟩,rfl⟩ := D.coords.surjective x
    change (D.word v u).val p=0
    rw [D.eval,rest]; change L v+0=0; rw [z]; rfl
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ne
  rw [Module.finrank_fin_fun] at dim
  obtain ⟨j⟩ : Nonempty (Word 5 ≃ₗ[F] L.ker) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  let J := L.ker.subtype.comp j.toLinearMap
  refine ⟨⟨p,sp,J,Subtype.val_injective.comp j.injective,?_⟩⟩
  rw [show J=L.ker.subtype.comp j.toLinearMap from rfl,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]

namespace Single
variable {D} (S : Single D)
def q (y:Word 5) := D.qBase (S.section5 y)
def h (y:Word 5) (u:Word 2) := D.ht (S.section5 y) u
def f (y:Word 5) (u:Word 2) := heightParity (D.word (S.section5 y) u).val
def b (v:Word 2) (y:Word 5) := S.f y v-S.f y 0

theorem azero (y:Word 5) : D.aConst (S.section5 y)=0 := by
  have m : S.section5 y∈S.section5.range := ⟨y,rfl⟩
  rw [S.onto] at m; have zero := LinearMap.mem_ker.mp m
  simpa only [aConst,S.group_eq,Finset.sum_singleton,show D.phase S.p (S.section5 y)=0 from zero,ZMod.val_zero]

theorem height_sum (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val) (ell : delta C=112) (y:Word 5) :
    (∑ u,S.h y u)=2*(S.q y).val := by
  have e := D.heights_plane hk ev (by omega) (S.section5 y)
  have one : D.nConst=1 := by simp [nConst,S.group_eq]
  rw [one,S.azero] at e; change (∑ u,D.ht (S.section5 y) u)=2*(D.qBase (S.section5 y)).val; omega

theorem nonnegative (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    {y:Word 5} (ne:y≠0) (u:Word 2) : 0≤S.h y u := by
  apply height_nonneg_word hd ev
  intro z; apply ne; apply S.inj
  exact (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp z)).trans S.section5.map_zero.symm

theorem qdeg (ev : ∀ x:C,2∣wt x.val) : degreeLE 2 S.q := by
  change degreeLE 2 ((fun x:C => halfBit x.val) ∘ (D.sectionL.comp S.section5).toAddMonoidHom)
  exact degree_precomp 2 _ _ (halfWeight_degree C ev)

theorem bdeg (ev : ∀ x:C,2∣wt x.val) (v:Word 2) : degreeLE 2 (S.b v) := by
  let R := D.word 0 v
  let fn (x:C) := diff R (fun y:C => heightParity y.val) x
  have d : degreeLE 2 fn := by
    intro a b c x
    have h := fourth_polarization ev R a b c x
    have ra (z:C) : dot R.val z.val=0 := (dot_comm _ _).trans (D.root v z)
    simpa only [fn,ra,zero_mul,mul_zero,add_zero] using h
  let L := D.sectionL.comp S.section5
  have eq : S.b v=fn ∘ L.toAddMonoidHom := by
    funext y; change heightParity (D.word (S.section5 y) v).val-_=heightParity (L y+R).val-_
    have k := D.root_add (S.section5 y) 0 v; rw [zero_add] at k; rw [k]; rfl
  rw [eq]; exact degree_precomp 2 _ _ d

theorem bzero (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ell : delta C=112) (v:Word 2) {y:Word 5} (ne:y≠0) (sing:S.q y=0) : S.b v y=0 := by
  have sum := S.height_sum hk ev ell y
  simp only [sing,ZMod.val_zero,Nat.cast_zero,mul_zero] at sum
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => S.nonnegative hd ev ne u)).mp sum
  change ((S.h y v:ℤ):F)-((S.h y 0:ℤ):F)=0
  rw [h v (Finset.mem_univ _),h 0 (Finset.mem_univ _),sub_self]

 

theorem origin (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ell : delta C=112) (v:Word 2) : S.b v 0=0 := by
  have eq := degree_sum_zero (mulDeg 2 2 (S.bdeg ev v) (addDeg 2 (constDeg 2 1) (S.qdeg ev))) (by decide)
  change (∑ y:Word 5,S.b v y*(1+S.q y))=0 at eq
  have row (y:Word 5) : S.b v y*(1+S.q y)=if y=0 then S.b v 0 else 0 := by
    by_cases z:y=0
    · subst y; simp [q,qBase,halfBit]
    · rw [if_neg z]; rcases bitCases (S.q y) with a|a
      · rw [S.bzero hk hd ev ell v z a,zero_mul]
      · rw [a]; exact (by decide : ∀ x:F,x*(1+1)=0) _
  simp_rw [row] at eq; simpa using eq

end Single
end Binary57.Chart
