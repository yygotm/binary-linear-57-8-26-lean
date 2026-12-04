import Binary57.IsotropicSplit
import Binary57.RootGood
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

structure Triangle (C : BinaryCode 57) where
  pt : Fin 3 ↪ Fin 57
  c : Fin 3 → C
  represents : ∀ (i:Fin 3) (x:C),dot x.val (c i).val=x.val (pt i)
  ns : ∀ i,halfBit (c i).val=1
  good : ∀ i,Good (pt i) (c i)
  orth : ∀ i j,dot (c i).val (c j).val=0

namespace Triangle
variable {C : BinaryCode 57} (A:Triangle C)
def U : Word 3 →ₗ[F] C := ∑ i,(LinearMap.proj i).smulRight (A.c i)
def bits (x:C) : Word 3 := fun i => x.val (A.pt i)
theorem U_apply (x:Word 3) : A.U x=∑ i,x i • A.c i := by simp [U,LinearMap.smulRight_apply,LinearMap.sum_apply]
theorem U_unit (i:Fin 3) : A.U (Isotropic.unit 3 i)=A.c i := by simp [U_apply,Isotropic.unit,Pi.single_apply,ite_smul]
theorem distinct (hi : Function.Injective (column C)) : Function.Injective A.c := by
  intro i j eq; apply A.pt.injective; apply hi
  apply AddMonoidHom.ext; intro x; change x.val (A.pt i)=x.val (A.pt j)
  rw [←A.represents i,←A.represents j,eq]

theorem U_bits (u:Word 3) : A.bits (A.U u)=0 := by
  funext i; change (column C (A.pt i)) (A.U u)=0
  rw [A.U_apply,map_sum]; apply Finset.sum_eq_zero; intro j _
  change u j*(A.c j).val (A.pt i)=0
  rw [←A.represents i,A.orth,mul_zero]

theorem form_eval (x:C) : Isotropic.eval (polarMap C) A.U x=A.bits x := by
  funext i; change dot x.val (A.U (Isotropic.unit 3 i)).val=x.val (A.pt i)
  rw [A.U_unit,A.represents]

theorem iso (u v:Word 3) : polarMap C (A.U u) (A.U v)=0 := by
  rw [Isotropic.eval_total _ _ (fun x y => dot_comm _ _),A.form_eval,A.U_bits]
  simp [dot]

theorem q_U (ev : ∀ x:C,2∣wt x.val) (u:Word 3) : halfBit (A.U u).val=∑ i,u i := by
  have add (a b:Word 3) : halfBit (A.U (a+b)).val=halfBit (A.U a).val+halfBit (A.U b).val := by
    rw [map_add,halfBit_add ev,show dot (A.U a).val (A.U b).val=0 from A.iso b a,add_zero]
  let q : Word 3 →+ F := ⟨⟨fun x => halfBit (A.U x).val,by simp [halfBit]⟩,add⟩
  change q u=_
  conv_lhs => rw [←Isotropic.decompose u,map_sum]
  apply Finset.sum_congr rfl; intro i _
  rcases Binary60.Low.bitCases (u i) with a|a
  · simp [a]
  · rw [a,one_smul]; change halfBit (A.U (Isotropic.unit 3 i)).val=1; rw [A.U_unit,A.ns]

theorem U_inj (hi : Function.Injective (column C)) (ev : ∀ x:C,2∣wt x.val) : Function.Injective A.U := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have q := A.q_U ev x; rw [hx] at q
  have zero : halfBit (0:C).val=0 := by simp [halfBit]
  rw [zero] at q
  have cases : x=0 ∨ ∃ i j:Fin 3,i≠j ∧ x=Isotropic.unit 3 i+Isotropic.unit 3 j :=
    (by decide : ∀ x:Word 3,(0:F)=∑ i,x i → x=0 ∨ ∃ i j:Fin 3,i≠j ∧ x=Isotropic.unit 3 i+Isotropic.unit 3 j) x q
  rcases cases with eq|⟨i,j,ne,eq⟩
  · exact eq
  · rw [eq,map_add,A.U_unit,A.U_unit] at hx
    exact (ne (A.distinct hi (Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val hx))))).elim

 

theorem period_zero (x:C) (zero:A.bits x=0) (u:Word 3) :
    heightParity (x+A.U u).val=heightParity x.val := by
  have subperiod (s:Finset (Fin 3)) :
      heightParity (x+A.U (∑ i∈s,u i • Isotropic.unit 3 i)).val=heightParity x.val := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s ns ih =>
      rw [Finset.sum_insert ns,map_add,add_comm (A.U (u i • _)),←add_assoc]
      let t := ∑ j∈s,u j • Isotropic.unit 3 j
      have bit : (x+A.U t).val (A.pt i)=0 := by
        change x.val (A.pt i)+(A.U t).val (A.pt i)=0
        rw [show x.val (A.pt i)=0 from congrFun zero i,show (A.U t).val (A.pt i)=0 from congrFun (A.U_bits t) i,add_zero]
      rcases Binary60.Low.bitCases (u i) with a|a
      · simpa only [a,zero_smul,map_zero,add_zero] using ih
      · simp only [a,one_smul,A.U_unit]; exact ((A.good i).2 (x+A.U t) bit).trans ih
  have h := subperiod Finset.univ; rwa [Isotropic.decompose] at h

end Triangle
end Binary57
