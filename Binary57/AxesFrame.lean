import Binary57.SixAuxAxesNormal
import Binary57.NineAux28Frame
namespace Binary57.Chart.AxesFrame
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

abbrev P := Plane×Plane
def firstAxis (x:P):Prop:=x.2=0
def secondAxis (x:P):Prop:=x.1=0
instance (x:P):Decidable (firstAxis x):=by unfold firstAxis; infer_instance
instance (x:P):Decidable (secondAxis x):=by unfold secondAxis; infer_instance

structure Frame (S:Finset P) : Prop where
  card:S.card=5
  no0:0∉S
  sum:∑ x∈S,x=0
  avoids:∀ x∈S,∀ y∈S,x≠y→x+y∉S

private theorem axis_card : ((Finset.univ:Finset Plane).erase 0).card=3:=by decide

private theorem first_axis_cap {S:Finset P} (H:Frame S):
    (S.filter firstAxis).card≤2:=by
  let A:Finset P:=S.filter firstAxis
  let W:Finset Plane:=A.image Prod.fst
  have i:Set.InjOn (Prod.fst:P→Plane) A:=by
    intro x hx y hy h
    exact Prod.ext h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have w:W.card=A.card:=Finset.card_image_of_injOn i
  have incl:W⊆Finset.univ.erase 0:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    have e:(x:P).2=0:=(Finset.mem_filter.mp hx).2
    refine Finset.mem_erase.mpr ⟨fun h=>?_,Finset.mem_univ _⟩
    have hh:x=0:=Prod.ext h e
    exact H.no0 (hh ▸ (Finset.mem_filter.mp hx).1)
  by_contra! h
  have ef:W=Finset.univ.erase 0:=Finset.eq_of_subset_of_card_le incl (by rw [w,axis_card]; exact h)
  have contains (x:Plane) (nx:x≠0): (x,(0:Plane))∈S:=by
    have hx:x∈W:=ef.symm ▸ Finset.mem_erase.mpr ⟨nx,Finset.mem_univ _⟩
    obtain ⟨q,hq,eq⟩:=Finset.mem_image.mp hx
    have f:q=(x,(0:Plane)):=Prod.ext eq (Finset.mem_filter.mp hq).2
    exact f ▸ (Finset.mem_filter.mp hq).1
  let a:=unit 2 0
  let b:=unit 2 1
  have aa: (a,(0:Plane))∈S:=contains a (by decide)
  have bb: (b,(0:Plane))∈S:=contains b (by decide)
  have ab:(a,(0:Plane))≠(b,(0:Plane)):=fun e=>(by decide : unit 2 0≠unit 2 1) (congrArg Prod.fst e)
  apply H.avoids _ aa _ bb ab
  change (a+b,(0:Plane)+0)∈S
  rw [add_zero]
  exact contains (a+b) (by decide)

def exchange : P≃ₗ[F] P := LinearEquiv.prodComm F Plane Plane

theorem frame_map {S:Finset P} (H:Frame S) (E:P≃ₗ[F] P) :
    Frame (S.map E.toEquiv.toEmbedding) :=by
  refine ⟨by rw [Finset.card_map,H.card],fun no=>?_,?_,?_⟩
  · obtain ⟨x,hx,h⟩:=Finset.mem_map.mp no
    exact H.no0 (E.map_eq_zero_iff.mp h ▸ hx)
  · rw [Finset.sum_map]
    change (∑ x∈S,E x)=0
    rw [←map_sum,H.sum,map_zero]
  · intro x hx y hy ne bad
    obtain ⟨u,hu,eu⟩:=Finset.mem_map.mp hx
    obtain ⟨v,hv,ev⟩:=Finset.mem_map.mp hy
    change E u=x at eu
    change E v=y at ev
    have ex:u≠v:=by intro e; apply ne; rw [←eu,←ev,e]
    have ee:E (u+v)∈S.map E.toEquiv.toEmbedding:=by rw [map_add,eu,ev]; exact bad
    obtain ⟨z,hz,eq⟩:=Finset.mem_map.mp ee
    have p:z=u+v:=E.injective eq
    exact H.avoids _ hu _ hv ex (p ▸ hz)

private theorem second_axis_cap {S:Finset P} (H:Frame S):
    (S.filter secondAxis).card≤2:=by
  have t:=first_axis_cap (frame_map H exchange)
  have r:(S.map exchange.toEquiv.toEmbedding).filter firstAxis=
      (S.filter secondAxis).map exchange.toEquiv.toEmbedding:=by
    ext x
    simp only [Finset.mem_filter,Finset.mem_map]
    change ((∃ a∈S,exchange a=x) ∧ firstAxis x) ↔
      ∃ a,(a∈S ∧ secondAxis a) ∧ exchange a=x
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,qa⟩
      exact ⟨a,⟨ha,qa⟩,rfl⟩
    · rintro ⟨a,⟨ha,qa⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,qa⟩
  rwa [r,Finset.card_map] at t

theorem split_frame {S:Finset P} (H:Frame S):
    S=(S.filter firstAxis)∪(S.filter secondAxis)∪(S.filter grid) ∧
    S.card=(S.filter firstAxis).card+(S.filter secondAxis).card+(S.filter grid).card :=by
  have set:S=(S.filter firstAxis)∪(S.filter secondAxis)∪(S.filter grid):=by
    ext x
    simp only [Finset.mem_union,Finset.mem_filter,firstAxis,secondAxis,grid]
    tauto
  have d0:Disjoint (S.filter firstAxis) (S.filter secondAxis):=by
    rw [Finset.disjoint_left]
    intro x hx hy
    have e:x=0:=Prod.ext (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
    exact H.no0 (e ▸ (Finset.mem_filter.mp hx).1)
  have d1:Disjoint ((S.filter firstAxis)∪(S.filter secondAxis)) (S.filter grid):=by
    rw [Finset.disjoint_left]
    intro x hx hg
    rcases Finset.mem_union.mp hx with e|e
    · exact (Finset.mem_filter.mp hg).2.2 (Finset.mem_filter.mp e).2
    · exact (Finset.mem_filter.mp hg).2.1 (Finset.mem_filter.mp e).2
  refine ⟨set,?_⟩
  conv_lhs => rw [set]
  rw [Finset.card_union_of_disjoint d1,Finset.card_union_of_disjoint d0]

theorem cardinalities {S:Finset P} (H:Frame S) (high:(S.filter grid).card=2):
    ((S.filter firstAxis).card=2 ∧ (S.filter secondAxis).card=1) ∨
    ((S.filter firstAxis).card=1 ∧ (S.filter secondAxis).card=2) :=by
  have f:=first_axis_cap H
  have s:=second_axis_cap H
  have t:=(split_frame H).2
  rw [H.card,high] at t
  omega

local instance : DecidableEq Plane := fun a b=>
  decidable_of_iff (a 0=b 0 ∧ a 1=b 1) ⟨fun v=>by
    funext i
    fin_cases i
    · exact v.1
    · exact v.2,fun e=>⟨congrFun e 0,congrFun e 1⟩⟩

theorem axis_pair_identification :
    ∀ a b x y:Plane,a≠0→b≠0→x≠0→y≠0→a≠b→a+b=x+y→
      (a=x ∧ b=y) ∨ (a=y ∧ b=x) :=by decide +kernel

end Binary57.Chart.AxesFrame
