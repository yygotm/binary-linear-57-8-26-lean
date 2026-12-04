import Binary57.NineAux24SixWeights
import Binary57.Aux24HyperbolicTriples

namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic ExcessEvaluation WittCoordinates
open NineZero.PairsAxes
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

def sevenInside (wide:Bool) (y:Word 7):Prop :=
  dot y (1:Word 7)=0 ∧ pattern7 wide y
instance (wide:Bool) (y:Word 7):Decidable (sevenInside wide y) := by unfold sevenInside; infer_instance

def sevenActive (wide:Bool) (i:Fin 7):Prop:=wide=false ∨ i≠6
instance (wide:Bool) (i:Fin 7):Decidable (sevenActive wide i):=by unfold sevenActive; infer_instance

theorem seven_active_law :
    ∀ (wide:Bool) (i:Fin 7), (∃ y:Word 6,pattern7 wide (evenSeven y) ∧ evenSeven y i=1)↔
      sevenActive wide i:=by
  unfold sevenActive
  decide +kernel

theorem seven_count_weights :
    ∀ wide:Bool,((Finset.univ:Finset (Word 7)).filter (fun y=>sevenInside wide y∧wt y=6)).card=
      if wide then 1 else 3:=by decide +kernel

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 7}
  {L:Submodule F (Word 6)} (H:CheckModel T L) (Q:L→F)

namespace CheckModel

noncomputable def eval7 : L→ₗ[F] Word 7:=
  (Binary57.Cost.permute H.perm).toLinearMap.comp (T.eval.comp L.subtype)

theorem eval7_inj:Function.Injective (H.eval7):=
  (Binary57.Cost.permute H.perm).injective.comp ((check_injective H).comp Subtype.val_injective)

theorem eval7_mem (y:Word 7):
    y∈(H.eval7).range↔sevenInside H.wide y:=by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,ea⟩:=H.E.surjective x.val
    have p:pattern7 H.wide (evenSeven a):=(H.inside a).mp (ea.symm ▸ x.property)
    have eq:H.eval7 x=evenSeven a:=by
      change Binary57.Cost.permute H.perm (T.eval x.val)=_
      rw [←ea,H.eval]
    rw [eq]
    refine ⟨?_,p⟩
    have r:evenSeven a∈evenSeven.range:=⟨a,rfl⟩
    rw [evenSeven_range,LinearMap.mem_ker] at r
    exact r
  · intro ⟨even,kw⟩
    have z:y∈evenSeven.range:=by rw [evenSeven_range,LinearMap.mem_ker]; exact even
    obtain ⟨a,rfl⟩:=z
    exact ⟨⟨H.E a,(H.inside a).mpr kw⟩,H.eval a⟩

theorem eval7_weight (x:L):wt (H.eval7 x)=wt (T.eval x.val):=by
  change wt (Binary57.Cost.permute H.perm (T.eval x.val))=wt (T.eval x.val)
  exact coordinate_permute_wt H.perm (T.eval x.val)

include H in
theorem active_equiv (i:Fin 7):(∃ x:L,H.eval7 x i=1)↔sevenActive H.wide i:=by
  rw [←seven_active_law]
  constructor
  · rintro ⟨x,x1⟩
    have p:=H.eval7_mem (H.eval7 x)
    have m:sevenInside H.wide (H.eval7 x):=p.mp ⟨x,rfl⟩
    have e:H.eval7 x∈evenSeven.range:=by
      rw [evenSeven_range,LinearMap.mem_ker]
      exact m.1
    obtain ⟨a,r⟩:=e
    exact ⟨a,r.symm ▸ m.2,r.symm ▸ x1⟩
  · rintro ⟨a,m,r⟩
    exact ⟨⟨H.E a,(H.inside a).mpr m⟩,(congrFun (H.eval a) i).trans r⟩

include H in
theorem triple_weights (E:Axes≃ₗ[F] L) (q:∀ x,Q (E x)=quad x)
    (inc:∀ i:Fin 7,(∑ x:L,if Q x=1 then ((T.eval x.val i).val:ℤ) else 0)=
                if ∃ x:L,T.eval x.val i=1 then 4 else 0):
    let a:=∑ x∈anisTriple,(wt (H.eval7 (E (x,0))):ℤ)
    let b:=∑ x∈anisTriple,(wt (H.eval7 (E (0,x))):ℤ)
    a=(if H.wide then 12 else 14) ∧ b=a:=by
  have r (i:Fin 7):=
    aux24_triple_counts T E q inc (H.perm i)
  have ic (i:Fin 7) :
      (∑ x∈anisTriple,((H.eval7 (E (x,0)) i).val:ℤ))=(if sevenActive H.wide i then 2 else 0) ∧
      (∑ x∈anisTriple,((H.eval7 (E (0,x)) i).val:ℤ))=(if sevenActive H.wide i then 2 else 0):=by
    dsimp only at r
    have e := r i
    change (∑ x∈anisTriple,((H.eval7 (E (x,0)) i).val:ℤ))=
      (∑ x∈anisTriple,((H.eval7 (E (0,x)) i).val:ℤ)) ∧
      (∑ x∈anisTriple,((H.eval7 (E (x,0)) i).val:ℤ))=
        (if ∃ x:L,H.eval7 x i=1 then 2 else 0) at e
    rw [if_congr (active_equiv H i) rfl rfl] at e
    exact ⟨e.2,e.1.symm.trans e.2⟩
  have e₁ :
      (∑ x∈anisTriple,(wt (H.eval7 (E (x,0))):ℤ))=(∑ i:Fin 7,if sevenActive H.wide i then 2 else 0):=by
    simp only [wt,norm_eq_sum,Nat.cast_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=> (ic i).1)
  have e₂ :
      (∑ x∈anisTriple,(wt (H.eval7 (E (0,x))):ℤ))=(∑ i:Fin 7,if sevenActive H.wide i then 2 else 0):=by
    simp only [wt,norm_eq_sum,Nat.cast_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=> (ic i).2)
  exact ⟨e₁.trans ((by decide : ∀ wide:Bool,(∑ i:Fin 7,if sevenActive wide i then (2:ℤ) else 0)=
      if wide then 12 else 14) H.wide),e₂.trans e₁.symm⟩

end CheckModel
end Binary57.NineAux24
