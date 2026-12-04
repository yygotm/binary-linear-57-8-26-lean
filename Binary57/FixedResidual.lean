import Binary57.CostModels
import Binary57.CostResidual
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def lengthR (i : Fin 9) := if i.val<6 then 9 else 11
def checksR (i : Fin 9) := if i.val<6 then 2 else 4
def checkLabels : Array (Array Nat) := #[#[1,2,2,3,3,3,3,3,3],#[1,2,2,2,3,3,3,3,3],#[1,2,2,2,2,3,3,3,3],#[1,1,2,2,3,3,3,3,3],#[1,1,2,2,2,3,3,3,3],#[1,1,1,2,2,2,3,3,3],#[3,5,6,7,9,10,11,12,13,14,15],#[5,6,7,8,9,10,11,12,13,14,15],#[3,5,6,8,9,10,11,12,13,14,15]]
def rowLabels : Array (Array Nat) := #[#[64,1,65,2,4,8,16,32,126],#[64,1,2,67,4,8,16,32,124],#[64,1,2,4,71,8,16,32,120],#[1,65,2,66,4,8,16,32,124],#[1,65,2,4,70,8,16,32,120],#[1,2,67,4,8,76,16,32,112],#[124,115,85,26,63,1,2,4,8,16,32],#[118,109,91,71,1,2,4,120,8,16,32],#[124,115,79,26,37,1,2,4,8,16,32]]

def label (i : Fin 9) (j : Fin (lengthR i)) : Word (checksR i) := unpack ((checkLabels[i.val]!)[j.val]!)
def generator (i : Fin 9) : Word 7 →ₗ[F] Word (lengthR i) :=
  LinearMap.pi (fun j => Binary60.dotLin (unpack ((rowLabels[i.val]!)[j.val]!)))
def syndrome (i : Fin 9) : Word (lengthR i) →ₗ[F] Word (checksR i) :=
  ∑ j : Fin (lengthR i),(LinearMap.proj (R:=F) (φ:=fun _ : Fin (lengthR i) => F) j).smulRight (label i j)
def pack7 (x : Word 7) : Nat := ∑ j,(x j).val*2^j.val
theorem packed_bound : ∀ x : Word 7,pack7 x<128 := by decide +kernel
def cube7 : Fin 128 ≃ Word 7 where
  toFun i := unpack i.val
  invFun x := ⟨pack7 x,packed_bound x⟩
  left_inv := fun i => Fin.ext ((by decide +kernel : ∀ i : Fin 128,pack7 (unpack i.val)=i.val) _)
  right_inv := (by decide +kernel : ∀ x : Word 7,unpack (pack7 x)=x)

 

theorem chart_weight : ∀ (i : Fin 9) (x : Fin 128),wt (generator i (unpack x.val))=(modelWeights i)[x.val]! := by
  intro i; fin_cases i <;> decide +kernel
theorem chart_check_unit : ∀ (i : Fin 9) (j : Fin 7),syndrome i (generator i (Pi.single j 1))=0 := by
  intro i; fin_cases i <;> decide +kernel
theorem model_inj (i : Fin 9) : Function.Injective (generator i) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨t,rfl⟩ := cube7.surjective x
  have w := chart_weight i t
  change generator i (unpack t.val)=0 at hx
  rw [hx] at w
  have h := (by decide +kernel : ∀ (i : Fin 9) (t : Fin 128), (modelWeights i)[t.val]! ≠ 0 ∨ t=0) i t
  by_cases e : t=0
  · subst t; decide +kernel
  · have ne := h.resolve_right e
    simp only [wt,hammingNorm_zero] at w
    simp [w.symm] at ne

theorem model_checks (i : Fin 9) (x : Word 7) : syndrome i (generator i x)=0 := by
  let L := (syndrome i).comp (generator i)
  have sum : (∑ j : Fin 7,x j • Pi.single j (1:F))=x := by funext j; simp [Finset.sum_apply,Pi.single_apply]
  change L x=0; conv_lhs => rw [←sum,map_sum]
  have zero (j : Fin 7) : L (x j • Pi.single j 1)=0 := by
    rw [map_smul,show L (Pi.single j 1)=0 from chart_check_unit i j,smul_zero]
  simp [zero]

def permute {I J : Type*} (e : I ≃ J) : (J → F) ≃ₗ[F] (I → F) where
  toFun x i := x (e i)
  invFun x j := x (e.symm j)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem perm_norm {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (x : J → F) :
    hammingNorm (permute e x)=hammingNorm x := by
  classical
  simp only [hammingNorm,Finset.card_filter]
  exact e.sum_comp (fun j => if x j≠0 then 1 else 0)

 

theorem model_equiv {I : Type*} [Fintype I] (E : Submodule F (I → F)) (i : Fin 9)
    (dim : Module.finrank F E=7) (e : I ≃ Fin (lengthR i))
    (same : ∀ x : Word (lengthR i),permute e x∈E ↔ syndrome i x=0) :
    ∃ φ : Word 7 ≃ₗ[F] E,∀ x : Fin 128,hammingNorm (φ (unpack x.val)).val=(modelWeights i)[x.val]! := by
  let G := (permute e).toLinearMap.comp (generator i)
  have mem (x : Word 7) : G x∈E := (same _).mpr (model_checks i x)
  let P := G.codRestrict E mem
  have inj : Function.Injective P := fun x y eq => model_inj i ((permute e).injective (congrArg Subtype.val eq))
  have surj : Function.Surjective P := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun,dim]
  refine ⟨LinearEquiv.ofBijective P ⟨inj,surj⟩,fun x => ?_⟩
  change hammingNorm (permute e (generator i (unpack x.val)))=_
  rw [perm_norm]; exact chart_weight i x
end Binary57.Cost
