import Binary57.SevenFour
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open Binary57.Marks.StarFrame (Q4 modelPair)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def E5 : Word 4→ₗ[F] Word 5 where
  toFun x := Fin.snoc x (∑ i,x i)
  map_add' x y := by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.snoc_last,Pi.add_apply,Finset.sum_add_distrib]
    · simp [Pi.add_apply]
  map_smul' v x := by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.snoc_last,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    · simp [Pi.smul_apply]

theorem E5_front (x:Word 4) (i:Fin 4):E5 x i.castSucc=x i:=by simp [E5]
theorem E5_last (x:Word 4):E5 x (Fin.last 4)=∑ i,x i:=by
  change Fin.snoc (α:=fun _:Fin 5=>F) x (∑ i,x i) (Fin.last 4)=_
  rw [Fin.snoc_last]

theorem E5_sum (x:Word 4):(∑ i:Fin 5,E5 x i)=0:=by
  rw [Fin.sum_univ_castSucc,E5_last]
  simp only [E5_front,CharTwo.add_self_eq_zero]

theorem E5_inj:Function.Injective E5:=by
  intro x y h; funext i
  simpa only [E5_front] using congrFun h i.castSucc

def rotateEven (e:Equiv.Perm (Fin 5)):Word 4→ₗ[F] Word 4 where
  toFun x i:=E5 x (e.symm i.castSucc)
  map_add' x y:=by funext i; rw [map_add,Pi.add_apply]; rfl
  map_smul' c x:=by
    funext i; rw [map_smul,Pi.smul_apply]
    rfl

theorem rotate_rule (e:Equiv.Perm (Fin 5)) (x:Word 4) (i:Fin 5):
    E5 (rotateEven e x) i=E5 x (e.symm i):=by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · have t:∑ j:Fin 5,E5 x (e.symm j)=0:=(Equiv.sum_comp e.symm (fun j=>E5 x j)).trans (E5_sum x)
    rw [Fin.sum_univ_castSucc] at t
    rw [E5_last]
    change (∑ j:Fin 4,E5 x (e.symm j.castSucc))=_
    have z:(∑ j:Fin 4,E5 x (e.symm j.castSucc))+E5 x (e.symm (Fin.last 4))=0:=t
    exact (by decide : ∀ a b:F,a+b=0→a=b) _ _ z
  · rw [E5_front]; rfl

def relabelEven (e:Equiv.Perm (Fin 5)):Word 4≃ₗ[F] Word 4 :=
  { rotateEven e with
    invFun := rotateEven e.symm
    left_inv := by
      intro x; apply E5_inj; funext i
      change E5 (rotateEven e.symm (rotateEven e x)) i=E5 x i
      rw [rotate_rule,rotate_rule,Equiv.symm_symm,e.symm_apply_apply]
    right_inv := by
      intro x; apply E5_inj; funext i
      change E5 (rotateEven e (rotateEven e.symm x)) i=E5 x i
      rw [rotate_rule,rotate_rule,Equiv.symm_symm,e.apply_symm_apply] }

theorem q_compatible : ∀ x:Word 4,Q4 x=((wt (E5 x)/2:ℕ):F) := by decide +kernel
theorem pair_compatible : ∀ x y:Word 4,modelPair x y=dot (E5 x) (E5 y) := by decide +kernel
theorem weight_if_one : ∀ x:Word 4,Q4 x=1→wt (E5 x)=2 := by decide +kernel
theorem q_relabel (e:Equiv.Perm (Fin 5)) (x:Word 4):Q4 (relabelEven e x)=Q4 x := by
  rw [q_compatible,q_compatible]
  have h:wt (E5 (relabelEven e x))=wt (E5 x):=by
    simp only [wt,norm_eq_sum]
    change (∑ i:Fin 5,(E5 (rotateEven e x) i).val)=_
    simp only [rotate_rule]
    exact Equiv.sum_comp e.symm (fun i=>(E5 x i).val)
  rw [h]

def point5 (i:Fin 5):Word 4:=fun j=>if j.castSucc=i then 0 else 1
theorem point5_eval : ∀ i:Fin 5,E5 (point5 i)=(fun j=>if j=i then 0 else 1):=by decide +kernel
theorem point5_zero : ∀ i:Fin 5,Q4 (point5 i)=0:=by decide +kernel
theorem point5_pair : ∀ i:Fin 5,∀ x:Word 4,modelPair (point5 i) x=E5 x i:=by decide +kernel
theorem point5_relabel (e:Equiv.Perm (Fin 5)) (i:Fin 5):relabelEven e (point5 i)=point5 (e i):=by
  apply E5_inj; funext j
  change E5 (rotateEven e (point5 i)) j=E5 (point5 (e i)) j
  rw [rotate_rule,point5_eval,point5_eval]
  simp only [e.symm_apply_eq]

 
theorem disjoint_pair_relabel (u v:Word 5) (hu:wt u=2) (hv:wt v=2)
    (dis:∀ i,u i*v i=0):
    ∃ e:Equiv.Perm (Fin 5),
      (∀ i:Fin 5,u (e i)=if i.val<2 then 1 else 0) ∧
      (∀ i:Fin 5,v (e i)=if 2 ≤ i.val ∧ i.val<4 then 1 else 0) := by
  let U:=Binary60.Low.supp u
  let V:=Binary60.Low.supp v
  have uc:U.card=2:=(Binary60.Low.card_supp u).trans (by simpa only [mass,wt,norm_eq_sum] using hu)
  have vc:V.card=2:=(Binary60.Low.card_supp v).trans (by simpa only [mass,wt,norm_eq_sum] using hv)
  have dj:Disjoint U V:=Finset.disjoint_left.mpr (fun i a b=>
    (mul_ne_zero (Binary60.Low.mem_supp.mp a) (Binary60.Low.mem_supp.mp b)) (dis i))
  obtain ⟨a,b,ab,UU⟩:=Finset.card_eq_two.mp uc
  obtain ⟨c,d,cd,VV⟩:=Finset.card_eq_two.mp vc
  have both:(U∪V).card=4:=by rw [Finset.card_union_of_disjoint dj,uc,vc]
  let R:Finset (Fin 5):=Finset.univ \ (U∪V)
  have rr:R.card=1:=by rw [show R=Finset.univ \ (U∪V) from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),both,Finset.card_univ,Fintype.card_fin]
  obtain ⟨r,re⟩:=Finset.card_eq_one.mp rr
  have ar:a∈U:=by rw [UU]; simp
  have br:b∈U:=by rw [UU]; simp
  have cr:c∈V:=by rw [VV]; simp
  have dr:d∈V:=by rw [VV]; simp
  have sepUV : ∀ i∈U,∀ j∈V,i≠j:=fun i hi j hj eq=>Finset.disjoint_left.mp dj (eq ▸ hi) hj
  have rnot : r∉U∪V := (Finset.mem_sdiff.mp (re.symm ▸ Finset.mem_singleton_self r)).2
  have rsep (i:Fin 5) (h:i∈U∪V):i≠r:=fun a=>rnot (a ▸ h)
  let f : Fin 5→Fin 5:=![a,b,c,d,r]
  have inj:Function.Injective f:=by
    intro i j eq
    have ac:=sepUV a ar c cr; have ad:=sepUV a ar d dr
    have bc:=sepUV b br c cr; have bd:=sepUV b br d dr
    have ra:=rsep a (Finset.mem_union_left _ ar); have rb:=rsep b (Finset.mem_union_left _ br)
    have rc:=rsep c (Finset.mem_union_right _ cr); have rd:=rsep d (Finset.mem_union_right _ dr)
    fin_cases i <;> fin_cases j
    all_goals first
    | rfl
    | simp [f] at eq
      exact False.elim (by first
        | exact ab eq | exact ab eq.symm | exact ac eq | exact ac eq.symm
        | exact ad eq | exact ad eq.symm | exact bc eq | exact bc eq.symm
        | exact bd eq | exact bd eq.symm | exact cd eq | exact cd eq.symm
        | exact ra eq | exact ra eq.symm | exact rb eq | exact rb eq.symm
        | exact rc eq | exact rc eq.symm | exact rd eq | exact rd eq.symm)
  let e:=Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have u1 (i:Fin 5) (m:i∈U):u i=1:=(Binary60.Low.bitCases _).resolve_left (Binary60.Low.mem_supp.mp m)
  have v1 (i:Fin 5) (m:i∈V):v i=1:=(Binary60.Low.bitCases _).resolve_left (Binary60.Low.mem_supp.mp m)
  have u0 (i:Fin 5) (m:i∉U):u i=0:=by by_contra h; exact m (Binary60.Low.mem_supp.mpr h)
  have v0 (i:Fin 5) (m:i∉V):v i=0:=by by_contra h; exact m (Binary60.Low.mem_supp.mpr h)
  refine ⟨e,?_,?_⟩
  · have c0 := u0 c (fun h=>Finset.disjoint_left.mp dj h cr)
    have d0 := u0 d (fun h=>Finset.disjoint_left.mp dj h dr)
    have r0 := u0 r (fun h=>rnot (Finset.mem_union_left _ h))
    intro i; change u (f i)=_
    fin_cases i <;> simp [f,u1 a ar,u1 b br,c0,d0,r0]
  · have a0 := v0 a (fun h=>Finset.disjoint_left.mp dj ar h)
    have b0 := v0 b (fun h=>Finset.disjoint_left.mp dj br h)
    have r0 := v0 r (fun h=>rnot (Finset.mem_union_right _ h))
    intro i; change v (f i)=_
    fin_cases i <;> simp [f,a0,b0,v1 c cr,v1 d dr,r0]
end Binary57.Chart.SevenEval
