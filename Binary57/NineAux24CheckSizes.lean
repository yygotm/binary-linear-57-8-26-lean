import Binary57.NineAux24Injective
import Binary57.OddLabelOrder
namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

private theorem gauss_cancel (u v:Word 6) (orth:ep u v=0)
    (uq:paritySeven u=0) (vq:paritySeven v=0):
    (∑ x:Word 6,sign (paritySeven x+twist u v x))=8 :=by
  let U:Finset (Word 6):=Finset.univ.filter (fun x=>ep u x=1)
  let V:Finset (Word 6):=Finset.univ.filter (fun x=>ep u x=0∧ep v x=1)
  have add (a b c:Word 6):ep a (b+c)=ep a b+ep a c:=by
    rw [ep_sym a _,ep_add,ep_sym b a,ep_sym c a]
  have u_stable (x:Word 6):x+u∈U↔x∈U:=by
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,add,ep_zero,add_zero]
  have v_stable (x:Word 6):x+v∈V↔x∈V:=by
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,add,orth,ep_zero,add_zero]
  have cancel (S:Finset (Word 6)) (a:Word 6) (same:∀ x,x+a∈S↔x∈S)
      (flip:∀ x∈S,sign (paritySeven (x+a))= -sign (paritySeven x)):
      ∑ x∈S,sign (paritySeven x)=0:=by
    have h:=Equiv.sum_comp (Equiv.addRight a) (fun x:Word 6=>if x∈S then sign (paritySeven x) else 0)
    change (∑ x:Word 6,if x+a∈S then sign (paritySeven (x+a)) else 0)=_ at h
    have row (x:Word 6):(if x+a∈S then sign (paritySeven (x+a)) else 0)=
        if x∈S then -sign (paritySeven x) else 0:=by
      rw [if_congr (same x) rfl rfl]
      by_cases t:x∈S
      · rw [if_pos t,if_pos t,flip x t]
      · rw [if_neg t,if_neg t]
    simp only [row,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_neg_distrib] at h
    omega
  have uc:=cancel U u u_stable (fun x hx=>by
    have m:ep u x=1:=(Finset.mem_filter.mp hx).2
    rw [paritySeven_add,show evenPolar x u=ep x u from ep_law x u,ep_sym x u,uq,m,add_zero,sign_add,show sign (1:F)= -1 by decide]
    ring)
  have vc:=cancel V v v_stable (fun x hx=>by
    have m:ep v x=1:=(Finset.mem_filter.mp hx).2.2
    rw [paritySeven_add,show evenPolar x v=ep x v from ep_law x v,ep_sym x v,vq,m,add_zero,sign_add,show sign (1:F)= -1 by decide]
    ring)
  have eq (x:Word 6):sign (paritySeven x+twist u v x)=sign (paritySeven x)-
      2*(if x∈U then sign (paritySeven x) else 0)-2*(if x∈V then sign (paritySeven x) else 0):=by
    simp only [twist,U,V,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (by decide : ∀ a b c:F,
      sign (a+(if b=0 ∧ c=0 then 0 else 1))=sign a-2*(if b=1 then sign a else 0)-
        2*(if b=0 ∧ c=1 then sign a else 0)) _ _ _
  simp only [eq,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,uc,vc,mul_zero,sub_zero]
  decide +kernel

def region (u v:Word 7) (a b:F):Finset (Fin 7):=
  Finset.univ.filter (fun i=>u i=a ∧ v i=b)

private theorem label_total (u v:Word 7):
    (region u v 0 0).card+(region u v 1 0).card+(region u v 0 1).card+(region u v 1 1).card=7 :=by
  have row (i:Fin 7):
      (if u i=0 ∧ v i=0 then 1 else 0)+(if u i=1 ∧ v i=0 then 1 else 0)+
      (if u i=0 ∧ v i=1 then 1 else 0)+(if u i=1 ∧ v i=1 then 1 else 0)=1 :=
    (by decide : ∀ a b:F,((if a=0∧b=0 then 1 else 0)+(if a=1∧b=0 then 1 else 0)+
      (if a=0∧b=1 then 1 else 0)+(if a=1∧b=1 then 1 else 0):ℕ)=1) _ _
  simp only [region,Finset.card_filter,←Finset.sum_add_distrib,row,Finset.sum_const,nsmul_eq_mul,mul_one]
  decide

private theorem counts (u v:Word 7):
    wt u=(region u v 1 0).card+(region u v 1 1).card ∧
    wt v=(region u v 0 1).card+(region u v 1 1).card ∧
    dot u v=((region u v 1 1).card:F):=by
  simp only [wt,norm_eq_sum,region,Finset.card_filter,←Finset.sum_add_distrib,dot,Nat.cast_sum]
  refine ⟨Finset.sum_congr rfl (fun i _=>?_),
    Finset.sum_congr rfl (fun i _=>?_),
    Finset.sum_congr rfl (fun i _=>?_)⟩
  · exact (by decide : ∀ a b:F,a.val=(if a=1∧b=0 then 1 else 0)+(if a=1∧b=1 then 1 else 0)) _ _
  · exact (by decide : ∀ a b:F,b.val=(if a=0∧b=1 then 1 else 0)+(if a=1∧b=1 then 1 else 0)) _ _
  · rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact (by decide : ∀ a b:F,a*b=(if a=1∧b=1 then (1:F) else 0)) _ _

private theorem disjoint_of_label (u v:Word 7) (h:region u v 1 1=∅):
    ∀ i,u i*v i=0:=by
  intro i
  have z:¬(u i=1 ∧ v i=1):=fun p=>by
    have m:i∈region u v 1 1:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩
    rw [h] at m
    exact Finset.notMem_empty _ m
  exact (by decide : ∀ a b:F,¬(a=1∧b=1)→a*b=0) _ _ z

theorem disjoint_checks (u v:Word 6) (un:u≠0) (vn:v≠0) (uv:u≠v) (ort:ep u v=0)
    (gauss:(∑ x:Word 6,sign (paritySeven x+twist u v x))= -8):
    ∃ a b:Word 6,a≠0∧b≠0 ∧ (∀ i,evenSeven a i*evenSeven b i=0) ∧
      wt (evenSeven a)=2 ∧ (wt (evenSeven b)=2∨wt (evenSeven b)=4) ∧
      ∀ x,(ep u x=0∧ep v x=0)↔(ep a x=0∧ep b x=0) :=by
  let x:=evenSeven u
  let y:=evenSeven v
  have wx:2∣wt x:=(by decide +kernel : ∀ u:Word 6,2∣wt (evenSeven u)) u
  have wy:2∣wt y:=(by decide +kernel : ∀ u:Word 6,2∣wt (evenSeven u)) v
  have c:=counts x y
  have n11:2∣(region x y 1 1).card:=(ZMod.natCast_eq_zero_iff _ _).mp (c.2.2.symm.trans ort)
  have n10:2∣(region x y 1 0).card:=by omega
  have n01:2∣(region x y 0 1).card:=by omega
  have all:=label_total x y
  have one:(region x y 1 1).card=0∨(region x y 1 0).card=0∨(region x y 0 1).card=0 :=by
    by_contra! not
    have e1:wt x=4:=by omega
    have e2:wt y=4:=by omega
    have q1:paritySeven u=0:=by unfold paritySeven; change (↑(wt x / 2):F)=0; rw [e1]; decide
    have q2:paritySeven v=0:=by unfold paritySeven; change (↑(wt y / 2):F)=0; rw [e2]; decide
    have r:=gauss_cancel u v ort q1 q2
    omega
  have aux : ∃ a b:Word 6,a≠0∧b≠0 ∧ (∀ i,evenSeven a i*evenSeven b i=0) ∧
      ∀ x,(ep u x=0∧ep v x=0)↔(ep a x=0∧ep b x=0):=by
    have neq:u+v≠0:=fun h=>uv ((by decide +kernel : ∀ a b:Word 6,a+b=0→a=b) _ _ h)
    rcases one with t|t|t
    · exact ⟨u,v,un,vn,disjoint_of_label x y (Finset.card_eq_zero.mp t),fun _=>Iff.rfl⟩
    · refine ⟨u,u+v,un,neq,fun i=>?_,fun p=>?_⟩
      · rw [map_add,Pi.add_apply]
        have n:¬(x i=1∧y i=0):=fun e=>by
          have m:i∈region x y 1 0:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
          rw [Finset.card_eq_zero.mp t] at m
          exact Finset.notMem_empty _ m
        exact (by decide : ∀ a b:F,¬(a=1∧b=0)→a*(a+b)=0) _ _ n
      · rw [ep_add]
        exact (by decide : ∀ a b:F,(a=0∧b=0)↔(a=0∧a+b=0)) _ _
    · refine ⟨u+v,v,neq,vn,fun i=>?_,fun p=>?_⟩
      · rw [map_add,Pi.add_apply]
        have n:¬(x i=0∧y i=1):=fun e=>by
          have m:i∈region x y 0 1:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
          rw [Finset.card_eq_zero.mp t] at m
          exact Finset.notMem_empty _ m
        exact (by decide : ∀ a b:F,¬(a=0∧b=1)→(a+b)*b=0) _ _ n
      · rw [ep_add]
        exact (by decide : ∀ a b:F,(a=0∧b=0)↔(a+b=0∧b=0)) _ _
  obtain ⟨a,b,an,bn,dis,e⟩:=aux
  have wa:2∣wt (evenSeven a):=(by decide +kernel : ∀ u:Word 6,2∣wt (evenSeven u)) a
  have wb:2∣wt (evenSeven b):=(by decide +kernel : ∀ u:Word 6,2∣wt (evenSeven u)) b
  have pa:wt (evenSeven a)≠0:=fun h=>an (evenSeven_inj ((hammingNorm_eq_zero.mp h).trans evenSeven.map_zero.symm))
  have pb:wt (evenSeven b)≠0:=fun h=>bn (evenSeven_inj ((hammingNorm_eq_zero.mp h).trans evenSeven.map_zero.symm))
  have sz:wt (evenSeven a)+wt (evenSeven b)≤7:=by
    simp only [wt,norm_eq_sum,←Finset.sum_add_distrib]
    have h:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin 7))) (fun i _=>
      (by decide : ∀ a b:F,a*b=0→a.val+b.val≤1) _ _ (dis i))
    exact h.trans (by decide)
  by_cases ha:wt (evenSeven a)=2
  · exact ⟨a,b,an,bn,dis,ha,by omega,e⟩
  · exact ⟨b,a,bn,an,fun i=>by rw [mul_comm,dis],by omega,by omega,fun x=>(e x).trans and_comm⟩

end Binary57.NineAux24
