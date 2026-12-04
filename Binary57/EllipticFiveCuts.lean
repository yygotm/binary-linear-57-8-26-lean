import Binary57.EllipticSixGraph
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57}

private noncomputable def hit (x c:C):ℤ:=if dot x.val c.val=0 then 1 else 0

 
theorem six_five_edge (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (six:(nonsing C).card=6) (S:Finset C) (gs:S⊆goods C) (size:S.card=5) :
    ∃ c∈S,∃ d∈S,c≠d ∧ dot c.val d.val=0 := by
  by_contra! no
  let n (x:C):ℤ:=∑ c∈S,hit x c
  have first (c:C) (mc:c∈S): (∑ x:C,L x*hit x c)=14:=by
    have id (x:C):L x*hit x c=(if dot x.val c.val=0 then L x else 0):=by unfold hit; split <;> simp
    simp_rw [id]; exact (six_mass hk hd ev hf hi ell hr six (gs mc)).2
  have second (c:C) (mc:c∈S) (d:C) (md:d∈S): (∑ x:C,L x*hit x c*hit x d)=1+(if d=c then 13 else 0):=by
    by_cases e:d=c
    · subst d; simp only [ite_true]; change _=(14:ℤ); rw [←first c mc]; apply Finset.sum_congr rfl; intro x _
      unfold hit; split <;> simp
    · rw [if_neg e,add_zero]
      have bit:dot c.val d.val=1:=(Binary60.Low.bitCases _).resolve_left (no c mc d md (Ne.symm e))
      have id (x:C):L x*hit x c*hit x d=(if dot x.val c.val=0 ∧ dot x.val d.val=0 then L x else 0):=by
        unfold hit; split_ifs <;> simp_all
      simp_rw [id]; exact (six_cross hk hd ev hf hi ell hr six (gs mc) (gs md) bit).1
  have s1:(∑ x:C,L x*n x)=70:=by
    simp only [n,Finset.mul_sum]; rw [Finset.sum_comm]
    calc
      _=∑ _c∈S,(14:ℤ):=Finset.sum_congr rfl first
      _=70:=by simp [size]
  have s2:(∑ x:C,L x*n x*n x)=90:=by
    have id (x:C):L x*n x*n x=∑ c∈S,∑ d∈S,L x*hit x c*hit x d:=by
      simp only [n,Finset.mul_sum,Finset.sum_mul]; rw [Finset.sum_comm]
    simp_rw [id]; rw [Finset.sum_comm]
    have row (c:C) (mc:c∈S):(∑ x:C,∑ d∈S,L x*hit x c*hit x d)=18:=by
      rw [Finset.sum_comm,Finset.sum_congr rfl (second c mc),Finset.sum_add_distrib]
      simp [size,mc]
    rw [Finset.sum_congr rfl row]; simp [size]
  have pos (x:C):0≤L x*((n x-1)*(n x-2)):=by
    apply mul_nonneg (L_nonneg hd ev x)
    by_cases u:2≤n x
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have v:=Finset.sum_nonneg (s:=(Finset.univ:Finset C)) (fun x _=>pos x)
  have id (x:C):L x*((n x-1)*(n x-2))=L x*n x*n x-3*(L x*n x)+2*L x:=by ring
  simp only [id,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,s1,s2,L_total hk ev hf hi ell hr,six] at v
  norm_num at v
end Binary57.Marks
