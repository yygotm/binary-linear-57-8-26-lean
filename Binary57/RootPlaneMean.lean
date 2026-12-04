import Binary57.TwoLayers
import Binary57.SelectedWalsh
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Chart
variable {C : BinaryCode 57} (D : Chart C 6 2)

noncomputable def nConst := (D.group 0).card
noncomputable def aConst (z : Word 6) : ℕ := ∑ i∈D.group 0,(D.phase i z).val
def qBase (z : Word 6) := halfBit (D.sectionL z).val
def ht (z : Word 6) (u : Word 2) := height (D.word z u).val

theorem q_descends (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val) (ub : delta C≠128)
    (z : Word 6) (u : Word 2) : halfBit (D.word z u).val=D.qBase z := by
  have e := map_add D.coords (z,(0:Word 2)) ((0:Word 6),u)
  change D.coords (z+0,0+u)=_ at e
  simp only [add_zero,zero_add] at e
  change halfBit (D.coords (z,u)).val=_
  rw [e,halfBit_add ev,D.root u,singular_radical_of_unbalanced hk ev ub (D.root u),add_zero,add_zero]
  rfl

theorem weights_plane (z : Word 6) :
    ∑ u,(wt (D.word z u).val:ℤ)=114-2*(D.nConst:ℤ)+4*(D.aConst z:ℤ) := by
  have h := D.weight_char 0 z
  have e : D.signedGroup 0 z=(D.nConst:ℤ)-2*(D.aConst z:ℤ) := by
    simp only [signedGroup,signed_bit,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul,mul_one,nConst,aConst,Nat.cast_sum]
  simp only [AddMonoidHom.zero_apply,show sign 0=1 by decide,mul_one,ite_true,e] at h
  norm_num1 at h; omega

 
theorem heights_plane (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val) (ub : delta C≠128)
    (z : Word 6) : 2*(∑ u,D.ht z u)=2*(D.aConst z:ℤ)+1-D.nConst+4*(D.qBase z).val := by
  have f (u : Word 2) := four_height (ev (D.word z u))
  simp_rw [D.q_descends hk ev ub] at f
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => f u)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,show Fintype.card (Word 2)=4 by decide,nsmul_eq_mul] at s
  have w := D.weights_plane z
  change (∑ u,(hammingNorm (D.word z u).val:ℤ))=_ at w
  unfold ht; omega

theorem height_nonneg_word {n} {E : BinaryCode n} (hd : HasMinDistanceAtLeast E 26)
    (ev : ∀ x:E,2∣wt x.val) (y : E) (ny : y≠0) : 0≤height y.val := by
  have h := hd _ y.property (fun e => ny (Subtype.ext e))
  have even := ev y
  unfold height halfBit
  simp only [ZMod.val_natCast]
  change 26≤wt y.val at h; change 26≤hammingNorm y.val at h
  change 2∣hammingNorm y.val at even; omega

theorem root_height_sum (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val) (ub : delta C≠128) :
    2*(D.ht 0 r01+D.ht 0 r10+D.ht 0 r11)=15-D.nConst := by
  have h := D.heights_plane hk ev ub 0
  rw [sum_four,show D.ht 0 0= -7 from by
    change height (D.coords (0:Word 6×Word 2)).val= -7; simp [height,halfBit]] at h
  simp only [qBase,map_zero,Submodule.coe_zero,halfBit,hammingNorm_zero,Nat.zero_div,
    Nat.cast_zero,ZMod.val_zero,aConst,AddMonoidHom.map_zero,Finset.sum_const_zero] at h
  omega

theorem root_size (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (ub : delta C≠128) :
    D.nConst%2=1 ∧ 1≤D.nConst ∧ D.nConst≤15 := by
  have p (u : Word 2) (h : u≠0) : 0≤D.ht 0 u := height_nonneg_word hd ev _ (fun e =>
      h (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp e)))
  have a := p r01 (by decide); have b := p r10 (by decide); have d := p r11 (by decide)
  have eq := D.root_height_sum hk ev ub; omega

def phaseLin (i : Fin 57) := (lincol C i).comp D.sectionL
noncomputable def constantMap : Word 6 →ₗ[F] (D.group 0 → F) :=
  LinearMap.pi (fun i => D.phaseLin i.val)

theorem kernel_zero (x : Word 6) (hx : x∈D.constantMap.ker) : D.aConst x=0 := by
  apply Finset.sum_eq_zero; intro i hi
  have v := congrFun (LinearMap.mem_ker.mp hx) (⟨i,hi⟩ : D.group 0)
  change D.phase i x=0 at v; rw [v,ZMod.val_zero]

private theorem extra_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → F) (d : degreeLE 2 f) (z : f 0=1) (card : 8≤Fintype.card G) :
    ∃ x:G,x≠0 ∧ f x=1 := by
  have lower := minimum_mass 2 f d ⟨0,by rw [z]; decide⟩
  by_contra! no
  have h (x:G) : (f x).val=if x=0 then 1 else 0 := by
    by_cases zero : x=0
    · subst x; rw [z,if_pos rfl]; decide
    · rw [if_neg zero,(Binary60.Low.bitCases _).resolve_right (no x zero)]; rfl
  unfold mass at lower; simp_rw [h] at lower; simp at lower; omega

private theorem zero_on_large {G : Type*} [AddCommGroup G] [Fintype G]
    (q : G → F) (d : degreeLE 2 q) (z : q 0=0) (card : 8≤Fintype.card G) :
    ∃ x:G,x≠0 ∧ q x=0 := by
  let f := fun x => (1:F)+q x
  have deg : degreeLE 2 f := Binary60.Low.addDeg 2 (Binary60.Low.constDeg 2 1) d
  obtain ⟨x,nz,v⟩ := extra_zero f deg (by change 1+q 0=1; rw [z,add_zero]) card
  exact ⟨x,nz,(by decide : ∀ b:F,1+b=1 → b=0) _ v⟩

private theorem ker_card {ι : Type} [Fintype ι] (f : Word 6 →ₗ[F] (ι → F)) (m : Fintype.card ι≤3) :
    8≤Fintype.card f.ker := by
  have h := f.finrank_range_add_finrank_ker
  have u := Submodule.finrank_le f.range
  rw [Module.finrank_fin_fun] at h
  rw [Module.finrank_fintype_fun_eq_card] at u
  rw [Module.card_eq_pow_finrank (K:=F)]
  change 2^3≤2^Module.finrank F f.ker
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem subspace_zero {n} {C : BinaryCode n} (ev : ∀ x:C,2∣wt x.val)
    (K : Submodule F (Word 6)) (L : Word 6 →ₗ[F] C) (card : 8≤Fintype.card K) :
    ∃ x:K,x≠0 ∧ halfBit (L x.val).val=0 := by
  let P := L.comp K.subtype
  apply zero_on_large (fun x:K => halfBit (P x).val) _ _ card
  · change degreeLE 2 ((fun y:C => halfBit y.val) ∘ P.toAddMonoidHom)
    exact degree_precomp 2 _ _ (halfWeight_degree C ev)
  · simp [halfBit]

theorem singular_kernel (ev : ∀ x:C,2∣wt x.val) (m : D.nConst≤3) :
    ∃ z : Word 6,z≠0 ∧ D.aConst z=0 ∧ D.qBase z=0 := by
  have m' : Fintype.card (D.group 0)≤3 := by rw [Fintype.card_coe]; exact m
  obtain ⟨x,nz,v⟩ := subspace_zero ev D.constantMap.ker D.sectionL (ker_card D.constantMap m')
  exact ⟨x.val,fun eq => nz (Subtype.ext eq),D.kernel_zero _ x.property,v⟩

theorem three_impossible (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (ub : delta C≠128) : D.nConst≠3 := by
  intro m
  obtain ⟨z,nz,az,qz⟩ := D.singular_kernel ev m.le
  have s := D.heights_plane hk ev ub z
  have nn := Finset.sum_nonneg (s:=Finset.univ) (fun (u:Word 2) _ =>
    height_nonneg_word hd ev (D.word z u) (fun e => nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))))
  change 0≤∑ u,D.ht z u at nn
  rw [az,qz,m] at s; norm_num at s; omega
end Chart
end Binary57
