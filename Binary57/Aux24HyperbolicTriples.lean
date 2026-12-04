import Binary57.Aux24IncidenceStructure
import Binary57.NineZeroPairsAxes

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates
open NineZero.PairsAxes
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def anisTriple : Finset Plane := Finset.univ.erase 0

theorem anisTriple_card : anisTriple.card=3:=by decide

theorem anisTriple_count (a b:F):
    (∑ x∈anisTriple,((x 0*a+x 1*b).val:ℤ))=if a=0∧b=0 then 0 else 2:=
  (by decide : ∀ a b:F,(∑ x∈anisTriple,((x 0*a+x 1*b).val:ℤ))=if a=0∧b=0 then 0 else 2) a b

theorem anisTriple_linear_count (f:Plane→ₗ[F] F):
    (∑ x∈anisTriple,((f x).val:ℤ))=if ∃ x,f x=1 then 2 else 0:=by
  have e (x:Plane):f x=x 0*f (unit 2 0)+x 1*f (unit 2 1):=by
    have b:∀ x:Plane,x=x 0 • unit 2 0+x 1 • unit 2 1:=by decide
    conv_lhs => rw [b x]
    rw [map_add,map_smul,map_smul]
    rfl
  have eq: (∑ x∈anisTriple,((f x).val:ℤ))=
      ∑ x∈anisTriple,((x 0*f (unit 2 0)+x 1*f (unit 2 1)).val:ℤ):=
    Finset.sum_congr rfl (fun x _=>congrArg (fun a:F=>(a.val:ℤ)) (e x))
  rw [eq,anisTriple_count]
  have z : ∀ a b:F,(∃ x:Plane,x 0*a+x 1*b=1)↔ ¬(a=0∧b=0):=by decide
  have t : (∃ x,f x=1)↔¬(f (unit 2 0)=0∧f (unit 2 1)=0):=by
    rw [←z]
    exact exists_congr (fun x=>congrArg (fun a:F=>a=1) (e x) |> iff_of_eq)
  rw [if_congr t rfl rfl]
  by_cases k:f (unit 2 0)=0∧f (unit 2 1)=0
  · rw [if_pos k,if_neg (not_not_intro k)]
  · rw [if_neg k,if_pos k]

variable {C:BinaryCode 57} {D:Chart C 6 2} {n:ℕ} (T:ExcessEvaluation D n)
  {L:Submodule F (Word 6)} {Q:L→F}

theorem aux24_triple_partition
    (degree:degreeLE 2 Q) (zero:Q 0=0) (dim:Module.finrank F L=4)
    (g:(∑ x:L,sign (Q x))=4):
    ∃ E:Axes≃ₗ[F] L, (∀ x,Q (E x)=quad x) ∧
      ∀ z:L,Q z=1↔
        (∃ x∈anisTriple,E (x,0)=z) ∨ (∃ x∈anisTriple,E (0,x)=z):=by
  obtain ⟨E,e⟩:=auxiliary_quad4 Q degree zero dim false g
  let P:=axesEquiv.trans E
  have q (x:Axes):Q (P x)=quad x:=(e (axesEquiv x)).trans (axes_form x)
  refine ⟨P,q,fun z=>?_⟩
  obtain ⟨x,rfl⟩:=P.surjective z
  rw [q]
  simp only [P.injective.eq_iff,Prod.mk.injEq,anisTriple,Finset.mem_erase,Finset.mem_univ,and_true]
  exact (by decide +kernel : ∀ x:Axes,quad x=1↔
    (∃ y:Plane,y≠0∧(y,0)=x)∨(∃ y:Plane,y≠0∧(0,y)=x)) x

private theorem two_axis_counts (a b c:Prop) [Decidable a] [Decidable b] [Decidable c]
    (h:(if a then (2:ℤ) else 0)+(if b then 2 else 0)=(if c then 4 else 0)):
    (if a then (2:ℤ) else 0)=(if b then 2 else 0) ∧
    (if a then (2:ℤ) else 0)=(if c then 2 else 0):=by
  by_cases ha:a <;> by_cases hb:b <;> by_cases hc:c
  all_goals first | (norm_num [ha,hb,hc] at h; norm_num [ha,hb,hc]) | (norm_num [ha,hb,hc] at h)

theorem aux24_triple_counts (E:Axes≃ₗ[F] L) (q:∀ x,Q (E x)=quad x)
    (inc:∀ i:Fin n,(∑ x:L,if Q x=1 then ((T.eval x.val i).val:ℤ) else 0)=
                if ∃ x:L,T.eval x.val i=1 then 4 else 0)
    (i:Fin n):
    let c₁:=∑ x∈anisTriple,((T.eval (E (x,0)).val i).val:ℤ)
    let c₂:=∑ x∈anisTriple,((T.eval (E (0,x)).val i).val:ℤ)
    c₁=c₂ ∧ c₁=(if ∃ x:L,T.eval x.val i=1 then 2 else 0) :=by
  let f := ((LinearMap.proj i).comp T.eval).comp (L.subtype.comp E.toLinearMap)
  let u := f.comp (LinearMap.inl F Plane Plane)
  let v := f.comp (LinearMap.inr F Plane Plane)
  have e := inc i
  rw [←Equiv.sum_comp E.toEquiv (fun x:L=>if Q x=1 then ((T.eval x.val i).val:ℤ) else 0)] at e
  simp only [LinearEquiv.coe_toEquiv,q] at e
  have axes : ∀ x:Axes,quad x=1↔ (x.1≠0∧x.2=0)∨(x.1=0∧x.2≠0):=by decide
  have swap (x:Axes) :
      (if quad x=1 then ((f x).val:ℤ) else 0)=
        (if x.1≠0∧x.2=0 then ((u x.1).val:ℤ) else 0)+
        (if x.1=0∧x.2≠0 then ((v x.2).val:ℤ) else 0):=by
    rw [if_congr (axes x) rfl rfl]
    rcases x with ⟨a,b⟩
    change (if (a≠0∧b=0)∨(a=0∧b≠0) then ((f (a,b)).val:ℤ) else 0)=
      (if a≠0∧b=0 then ((u a).val:ℤ) else 0)+(if a=0∧b≠0 then ((v b).val:ℤ) else 0)
    by_cases az:a=0 <;> by_cases bz:b=0 <;>
      simp only [az,bz,ne_eq,not_true,not_false_eq_true,ite_true,ite_false,true_and,and_true,
        and_false,false_and,true_or,false_or,or_false,add_zero,zero_add]
    · subst a; rfl
    · subst b; rfl
  have left (x:Plane) :
      (∑ y:Plane,if x≠0∧y=0 then ((u x).val:ℤ) else 0)=
        if x≠0 then ((u x).val:ℤ) else 0:=by
    by_cases h:x=0
    · simp only [h,ne_eq,not_true,false_and,ite_false,Finset.sum_const_zero]
    · simp only [h,ne_eq,not_false_eq_true,true_and,ite_true,Finset.sum_ite_eq',Finset.mem_univ]
  have right (x:Plane) :
      (∑ y:Plane,if x=0∧y≠0 then ((v y).val:ℤ) else 0)=
        if x=0 then (∑ y∈anisTriple,((v y).val:ℤ)) else 0:=by
    by_cases h:x=0
    · simp only [h,true_and,ite_true]
      rw [show anisTriple=Finset.univ.filter (fun x=>x≠0) from by ext; simp [anisTriple],Finset.sum_filter]
    · simp only [h,false_and,ite_false,Finset.sum_const_zero]
  change (∑ x:Axes,if quad x=1 then ((f x).val:ℤ) else 0)=_ at e
  simp only [swap,Finset.sum_add_distrib,Fintype.sum_prod_type,left,right,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  have hh:(∑ x:Plane,if x≠0 then ((u x).val:ℤ) else 0)=∑ x∈anisTriple,((u x).val:ℤ):=by
    rw [show anisTriple=Finset.univ.filter (fun x=>x≠0) from by ext; simp [anisTriple],Finset.sum_filter]
  rw [hh] at e
  change (∑ x∈anisTriple,((u x).val:ℤ))=(∑ x∈anisTriple,((v x).val:ℤ)) ∧
    (∑ x∈anisTriple,((u x).val:ℤ))=(if ∃ x:L,T.eval x.val i=1 then 2 else 0)
  rw [anisTriple_linear_count,anisTriple_linear_count] at e ⊢
  exact two_axis_counts _ _ _ e

end Binary57.Chart
