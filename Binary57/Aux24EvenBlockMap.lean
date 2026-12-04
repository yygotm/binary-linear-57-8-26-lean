import Binary57.WittQuotientLift
import Binary57.Aux24EightBlocks
import Binary57.Aux24Decomposition
import Binary57.SixAuxBlockChart
namespace Binary57.EightEven
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates ExcessEvaluation
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

abbrev XY := Plane×Plane
abbrev Layout := XY×Plane

def fourWord (x:Plane) (r:F):Word 4:=
  ![x 0+r,x 1+r,x 0+x 1+r,r]

def block44 : Layout→ₗ[F] Word 8 where
  toFun p:=![fourWord p.1.1 (p.2 0) 0,fourWord p.1.1 (p.2 0) 1,
    fourWord p.1.1 (p.2 0) 2,fourWord p.1.1 (p.2 0) 3,
    fourWord p.1.2 (p.2 1) 0,fourWord p.1.2 (p.2 1) 1,
    fourWord p.1.2 (p.2 1) 2,fourWord p.1.2 (p.2 1) 3]
  map_add' a b:=by funext i; fin_cases i <;> simp [fourWord,Pi.add_apply] <;> abel
  map_smul' a p:=by funext i; fin_cases i <;> simp [fourWord,Pi.smul_apply,smul_eq_mul] <;> ring

def inverse44 (u:Word 8):Layout :=
  ((![u 0+u 3,u 1+u 3],![u 4+u 7,u 5+u 7]),![u 3,u 7])

def firstFour : Word 8:=fun i=>if i.val<4 then 1 else 0

theorem block44_injective : Function.Injective block44 :=by
  have e:∀ p:Layout,inverse44 (block44 p)=p:=by decide +kernel
  exact Function.LeftInverse.injective e

theorem block44_range (y:Word 8):
    y∈block44.range ↔ dot firstFour y=0 ∧ dot fullEight y=0 :=by
  constructor
  · rintro ⟨x,rfl⟩
    exact (by decide +kernel : ∀ x:Layout,dot firstFour (block44 x)=0 ∧ dot fullEight (block44 x)=0) x
  · intro h
    exact ⟨inverse44 y,(by decide +kernel :
      ∀ y:Word 8,dot firstFour y=0 ∧ dot fullEight y=0→block44 (inverse44 y)=y) y h⟩

theorem block44_half : ∀ p:Layout,halfBit (block44 p)=anis p.1.1+anis p.1.2:=by decide +kernel

theorem block44_weight (p:Layout):wt (block44 p)=
    (if p.1.1=0 then 4*(p.2 0).val else 2)+(if p.1.2=0 then 4*(p.2 1).val else 2) :=
  (by decide +kernel : ∀ p:Layout,wt (block44 p)=
    (if p.1.1=0 then 4*(p.2 0).val else 2)+(if p.1.2=0 then 4*(p.2 1).val else 2)) p

theorem block44_rad :
    ∀ p:Layout,(∀ q:Layout,dot (block44 p) (block44 q)=0)↔p.1=0:=by decide +kernel

theorem block44_full : block44 ((0:XY),1)=fullEight:=by decide

variable {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 8)

structure Block44 (T:ExcessEvaluation D 8) where
  E:Layout≃ₗ[F] Word 6
  p:Equiv.Perm (Fin 8)
  commutes:∀ x,Binary57.Cost.permute p (T.eval (E x))=block44 x

theorem block44_coordinates (inj:Function.Injective T.eval)
    (a:Word 8) (wa:wt a=4)
    (range:∀ y:Word 8,y∈T.eval.range↔dot a y=0 ∧ dot fullEight y=0):
    Nonempty (Block44 T) :=by
  obtain ⟨e,ha⟩:=equal_weight_permutation a firstFour (wa.trans (by decide))
  let P:=Binary57.Cost.permute e
  let M:=P.toLinearMap.comp T.eval
  have mi:Function.Injective M:=P.injective.comp inj
  have r:M.range=block44.range:=by
    ext y
    obtain ⟨z,rfl⟩:=P.surjective y
    have t:P z∈M.range↔z∈T.eval.range:=by
      constructor
      · rintro ⟨x,h⟩
        exact ⟨x,P.injective h⟩
      · rintro ⟨x,rfl⟩
        exact ⟨x,rfl⟩
    rw [t,range,block44_range,←ha,coordinate_permute_dot]
    have a:dot fullEight (P z)=dot fullEight z:=by
      have e:=coordinate_permute_dot e fullEight z
      have same:P fullEight=fullEight:=by funext i; rfl
      rw [same] at e
      exact e
    rw [a]
  let Q:=LinearEquiv.ofInjective M mi
  let B:=LinearEquiv.ofInjective block44 block44_injective
  let K:=LinearEquiv.ofEq block44.range M.range r.symm
  let E:=B.trans (K.trans Q.symm)
  refine ⟨⟨E,e,fun x=>?_⟩⟩
  change ((Q (Q.symm (K (B x)))).val)=block44 x
  rw [Q.apply_symm_apply]
  rfl

namespace Block44
variable {T} (B:Block44 T)

theorem radical_coord (x:Layout):B.E x∈evaluationRadical T.eval ↔ x.1=0 :=by
  rw [mem_evaluationRadical,←block44_rad]
  constructor
  · intro h y
    rw [←B.commutes,←B.commutes,coordinate_permute_dot]
    exact h (B.E y)
  · intro h y
    obtain ⟨z,rfl⟩:=(B.E).surjective y
    rw [←coordinate_permute_dot B.p,B.commutes,B.commutes]
    exact h z

include B in
theorem radical_dim : Module.finrank F (evaluationRadical T.eval)=2 :=by
  let K:=evaluationRadical T.eval
  let L:Plane→ₗ[F] Word 6:=(B.E).toLinearMap.comp (LinearMap.inr F XY Plane)
  have li:Function.Injective L:=fun _ _ h=>congrArg Prod.snd ((B.E).injective h)
  have eq:K=L.range:=by
    ext x
    obtain ⟨⟨y,w⟩,rfl⟩:=(B.E).surjective x
    constructor
    · intro h
      have z:y=0:=(B.radical_coord (y,w)).mp h
      rw [z]
      exact ⟨w,rfl⟩
    · rintro ⟨a,e⟩
      have ee:((0:XY),a)=(y,w):=(B.E).injective e
      exact (B.radical_coord (y,w)).mpr (congrArg Prod.fst ee).symm
  change Module.finrank F K=2
  rw [eq,LinearMap.finrank_range_of_inj li,Module.finrank_fin_fun]

theorem wt_coord (x:Layout):wt (T.eval (B.E x))=wt (block44 x):=by
  rw [←B.commutes,coordinate_permute_wt]

theorem half_coord (x:Layout):halfBit (T.eval (B.E x))=anis x.1.1+anis x.1.2:=by
  rw [halfBit,show hammingNorm (T.eval (B.E x))=wt (block44 x) from B.wt_coord x]
  exact (by
    have p:=block44_half x
    rw [halfBit] at p
    exact p)

include B in
theorem radical_zero : ∀ p∈evaluationRadical T.eval,halfBit (T.eval p)=0:=by
  intro p hp
  obtain ⟨x,rfl⟩:=(B.E).surjective p
  rw [B.half_coord,(B.radical_coord x).mp hp]
  decide

end Block44
end Binary57.EightEven
