import Binary57.OddAuxWeights
import Binary57.Aux24HyperbolicTriples
import Binary57.NineAux24TripleShapes

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open NineZero.PairsAxes
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

structure PositiveFrame (Ω:Finset (Word 8)) where
  rows : Bool→Fin 3→Word 8
  images : Ω=(Finset.univ.image (rows false))∪(Finset.univ.image (rows true))
  distinct : ∀ col, Function.Injective (rows col)
  disjoint : ∀ i j,rows false i≠rows true j
  sum : ∀ col,∑ i,rows col i=0

namespace PositiveFrame
variable {Ω:Finset (Word 8)} (X:PositiveFrame Ω)

include X in
theorem cardinal : Ω.card=6:=by
  rw [X.images,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ (X.distinct false),
    Finset.card_image_of_injective _ (X.distinct true)]
  · decide
  · rw [Finset.disjoint_left]
    intro y a b
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp a
    obtain ⟨j,_,e⟩:=Finset.mem_image.mp b
    exact X.disjoint i j e.symm

theorem row_mem (c:Bool) (i:Fin 3):X.rows c i∈Ω:=by
  have e : X.rows c i ∈ (Finset.univ.image (X.rows false))∪(Finset.univ.image (X.rows true)):=by
    cases c
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact (congrArg (fun S:Finset (Word 8)=>X.rows c i∈S) X.images).mpr e

theorem sum_rows (f:Word 8→ℤ):∑ x∈Ω,f x=∑ i:Fin 3,f (X.rows false i)+∑ i:Fin 3,f (X.rows true i):=by
  conv_lhs => rw [X.images]
  rw [Finset.sum_union,Finset.sum_image (X.distinct false).injOn,Finset.sum_image (X.distinct true).injOn]
  rw [Finset.disjoint_left]
  intro x a b
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp a
  obtain ⟨j,_,e⟩:=Finset.mem_image.mp b
  exact X.disjoint i j e.symm

end PositiveFrame

private theorem quad_image (x:Axes):quad x=1↔
    (∃ j:Fin 3,(NineAux24.tripleIndex j,0)=x)∨∃ j:Fin 3,(0,NineAux24.tripleIndex j)=x:=
  (by decide +kernel : ∀ x:Axes,quad x=1↔
    (∃ j:Fin 3,(NineAux24.tripleIndex j,0)=x)∨∃ j:Fin 3,(0,NineAux24.tripleIndex j)=x) x

namespace ModelInput
variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8}
  {L:Submodule F (Word 6)} (H:ModelInput T L) (Q:L→F)

noncomputable def positive : Finset (Word 8):=
  ((Finset.univ:Finset L).filter (fun x=>Q x=1)).image H.value

theorem positive_iff (x:L):H.value x∈H.positive Q↔Q x=1:=by
  rw [positive,Finset.mem_image]
  exact ⟨fun ⟨y,m,e⟩=>H.value_inj e ▸ (Finset.mem_filter.mp m).2,
    fun m=>⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩,rfl⟩⟩

theorem positive_partition (dim:Module.finrank F L=4) (deg:degreeLE 2 Q) (qz:Q 0=0)
    (g:(∑ x:L,sign (Q x))=4)
    (inc:∀ i:Fin 8,(∑ x:L,if Q x=1 then ((T.eval x.val i).val:ℤ) else 0)=
                if ∃ x:L,T.eval x.val i=1 then 4 else 0):
    ∃ X:PositiveFrame (H.positive Q),∀ c i,(∑ j:Fin 3,((X.rows c j i).val:ℤ))=
       if ∃ x:L,H.value x i=1 then 2 else 0:=by
  obtain ⟨E,q,_⟩:=aux24_triple_partition (Q:=Q) deg qz dim g
  let a:Plane→ₗ[F] Word 8:=H.value.comp (E.toLinearMap.comp (LinearMap.inl F Plane Plane))
  let b:Plane→ₗ[F] Word 8:=H.value.comp (E.toLinearMap.comp (LinearMap.inr F Plane Plane))
  let r := NineAux24.tripleIndex
  let row (c:Bool):Fin 3→Word 8:=if c then b ∘ r else a ∘ r
  have ai:Function.Injective a:=fun _ _ e=>congrArg Prod.fst (E.injective (H.value_inj e))
  have bi:Function.Injective b:=fun _ _ e=>congrArg Prod.snd (E.injective (H.value_inj e))
  have s (u:Plane→ₗ[F] Word 8):∑ i:Fin 3,u (r i)=0:=
    (map_sum u r Finset.univ).symm.trans ((congrArg u NineAux24.triple_index_sum).trans u.map_zero)
  have eq:H.positive Q=(Finset.univ.image (row false))∪(Finset.univ.image (row true)):=by
    ext z
    simp only [positive,Finset.mem_image,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,x1,rfl⟩
      obtain ⟨p,rfl⟩:=E.surjective x
      rw [q] at x1
      rcases (quad_image p).mp x1 with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact Or.inl ⟨j,rfl⟩
      · exact Or.inr ⟨j,rfl⟩
    · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact ⟨E (r j,0),(q _).trans ((quad_image _).mpr (Or.inl ⟨j,rfl⟩)),rfl⟩
      · exact ⟨E (0,r j),(q _).trans ((quad_image _).mpr (Or.inr ⟨j,rfl⟩)),rfl⟩
  let P:PositiveFrame (H.positive Q):=⟨row,eq,(fun c=>by
      cases c
      · exact ai.comp NineAux24.triple_index_law
      · exact bi.comp NineAux24.triple_index_law),
      (fun i j r0=>by
        have e:(r i,0)=((0:Plane),r j):=E.injective (H.value_inj r0)
        exact (by decide : ∀ i:Fin 3,r i≠0) i (congrArg Prod.fst e)),
      (fun c=>by cases c; exact s a; exact s b)⟩
  refine ⟨P,fun c i=>?_⟩
  have r0:=aux24_triple_counts T E q inc (H.perm i)
  have eq (f:Plane→Word 8):
      (∑ j:Fin 3,((f (r j) i).val:ℤ))=∑ x∈anisTriple,((f x i).val:ℤ):=by
    rw [←NineAux24.triple_index_image,Finset.sum_image NineAux24.triple_index_law.injOn]
  cases c
  · change (∑ j:Fin 3,((a (r j) i).val:ℤ))=_
    rw [eq a]
    exact r0.2
  · change (∑ j:Fin 3,((b (r j) i).val:ℤ))=_
    rw [eq b]
    exact r0.1.symm.trans r0.2

theorem positive_row_weights (X:PositiveFrame (H.positive Q))
    (inc:∀ c i,(∑ j:Fin 3,((X.rows c j i).val:ℤ))=if ∃ x:L,H.value x i=1 then 2 else 0):
    ∀ c,(∑ j:Fin 3,(wt (X.rows c j):ℤ))=2*((Finset.univ.filter (fun i:Fin 8=>∃ x:L,H.value x i=1)).card:ℤ):=by
  intro c
  simp only [wt,norm_eq_sum,Nat.cast_sum]
  rw [Finset.sum_comm]
  simp only [inc,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  ring

end ModelInput
end Binary57.EightOdd
