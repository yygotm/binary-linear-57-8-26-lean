import Binary57.TenComplement
namespace Binary57.TenComplement
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def edge (e:Fin 4↪Fin 10) (i:Fin 3):Word 10:=unit 10 (e i.castSucc)+unit 10 (e 3)
def star (e:Fin 4↪Fin 10):Word 3→ₗ[F] Word 10:=
  ∑ i:Fin 3,(LinearMap.proj i).smulRight (edge e i)
theorem star_apply (e:Fin 4↪Fin 10) (x:Word 3):star e x=∑ i:Fin 3,x i • edge e i:=by
  simp only [star,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

theorem star_leaf (e:Fin 4↪Fin 10) (x:Word 3) (i:Fin 3):(star e x) (e i.castSucc)=x i:=by
  have ne:(3:Fin 4)≠i.castSucc:=by exact (Fin.castSucc_ne_last i).symm
  have h (j:Fin 3):(edge e j) (e i.castSucc)=if j=i then 1 else 0:=by
    simp only [edge,Pi.add_apply,unit,Pi.single_apply,e.injective.eq_iff,Fin.castSucc_inj,Ne.symm ne,ite_false,add_zero,eq_comm]
  rw [star_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,h,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem star_off (e:Fin 4↪Fin 10) (x:Word 3) (j:Fin 10) (off:∀ i,j≠e i):(star e x) j=0 := by
  have h (i:Fin 3):(edge e i) j=0:=by
    simp only [edge,Pi.add_apply,unit,Pi.single_apply,if_neg (off i.castSucc),if_neg (off 3),add_zero]
  rw [star_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,h,smul_zero,Finset.sum_const_zero]

theorem star_axis (e:Fin 4↪Fin 10) (i:Fin 3):star e (unit 3 i)=edge e i:=by
  rw [star_apply]
  simp only [unit,Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem wt_two (i j:Fin 10) (ne:i≠j):wt (unit 10 i+unit 10 j)=2 := by
  have h : (Finset.univ.filter (fun k:Fin 10=>(unit 10 i+unit 10 j) k≠0))={i,j}:=by
    ext t
    by_cases k:t=i
    · subst t; simp [unit,Pi.single_apply,ne]
    · by_cases h:t=j
      · subst t; simp [unit,Pi.single_apply,k]
      · simp [unit,Pi.single_apply,Ne.symm k,Ne.symm h,k,h]
  change (Finset.univ.filter (fun k:Fin 10=>(unit 10 i+unit 10 j) k≠0)).card=2
  rw [h,Finset.card_pair ne]

theorem edge_wt (e:Fin 4↪Fin 10) (i:Fin 3):wt (edge e i)=2:=
  wt_two _ _ (fun h=>Fin.castSucc_ne_last i (e.injective h))

theorem pair_edge_wt (e:Fin 4↪Fin 10) (i j:Fin 3) (ne:i≠j): wt (edge e i+edge e j)=2:=by
  have h:edge e i+edge e j=unit 10 (e i.castSucc)+unit 10 (e j.castSucc):=by
    unfold edge
    have a:unit 10 (e 3)+unit 10 (e 3)=0:=(add_eq_zero_iff_eq _ _).mpr rfl
    calc
      _=unit 10 (e i.castSucc)+unit 10 (e j.castSucc)+(unit 10 (e 3)+unit 10 (e 3)):=by abel
      _=_:=by rw [a,add_zero]
  rw [h]
  exact wt_two _ _ (fun h=>ne (Fin.castSucc_injective _ (e.injective h)))

theorem comp_wt (x:Word 10):wt (x+one)+wt x=10 := by
  simp only [wt,norm_eq_sum,←Finset.sum_add_distrib,Pi.add_apply]
  have row (i:Fin 10):((x i+one i).val+(x i).val)=1:=(by decide : ∀ a:F,(a+1).val+a.val=1) _
  rw [Finset.sum_congr rfl (fun i _=>row i)]
  decide

theorem projection (T:Word 6→ₗ[F] Word 10) (inj:Function.Injective T)
    (cap:∀ x,wt (T x)≤8) (Q:Word 10→ₗ[F] Word 3) (ker:Q.ker=(addOne T).range)
    (e:Fin 4↪Fin 10) (eq:∀ i:Fin 3,Q (unit 10 (e i.castSucc))=Q (unit 10 (e 3))) :
    ∃ P:Word 3→ₗ[F] Word 6,Function.Injective P ∧
      (∀ i:Fin 3,wt (T (P (unit 3 i)))=2 ∨ wt (T (P (unit 3 i)))=8) ∧
      (∀ i j:Fin 3,i≠j→wt (T (P (unit 3 i)+P (unit 3 j)))=2 ∨
        wt (T (P (unit 3 i)+P (unit 3 j)))=8) := by
  let R:=(addOne T).range
  have sub (x:Word 3):star e x∈R:=by
    change star e x∈(addOne T).range
    rw [←ker,LinearMap.mem_ker,star_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,edge,map_add,eq,(add_eq_zero_iff_eq _ _).mpr rfl,smul_zero]
  let J:=LinearEquiv.ofInjective (addOne T) (addOne_inj T inj cap)
  let L:=J.symm.toLinearMap.comp ((star e).codRestrict R sub)
  let P:Word 3→ₗ[F] Word 6:=(LinearMap.fst F (Word 6) F).comp L
  have law (x:Word 3):T (P x)+(L x).2 • one=star e x:=by
    have h:=congrArg Subtype.val (J.apply_symm_apply ⟨star e x,sub x⟩)
    change addOne T (L x)=star e x at h
    rw [←Prod.eta (L x),addOne_apply] at h
    exact h
  have I:Function.Injective P:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x z
    have h:=law x
    rw [z,map_zero,zero_add] at h
    rcases Binary60.Low.bitCases (L x).2 with h0|h1
    · rw [h0,zero_smul] at h
      funext i
      rw [←star_leaf e x i,←h]
      rfl
    · have c:(Finset.univ.image e).card=4:=by
        rw [Finset.card_image_of_injective _ e.injective,Finset.card_univ,Fintype.card_fin]
      obtain ⟨j,jm⟩:=Finset.card_pos.mp
        (show 0<((Finset.univ:Finset (Fin 10)) \ Finset.univ.image e).card by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),c,Finset.card_univ,Fintype.card_fin]; decide)
      have r:∀ i,j≠e i:=fun i h=>(Finset.mem_sdiff.mp jm).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)
      rw [h1,one_smul] at h
      have x0:=congrFun h j
      rw [star_off e x j r] at x0
      exact (one_ne_zero x0).elim
  have rare (x:Word 3) (q:wt (star e x)=2):wt (T (P x))=2 ∨ wt (T (P x))=8:=by
    have h:=law x
    rcases Binary60.Low.bitCases (L x).2 with h0|h1
    · rw [h0,zero_smul,add_zero] at h
      exact Or.inl (by rw [h]; exact q)
    · rw [h1,one_smul] at h
      have n:=comp_wt (T (P x)); rw [h,q] at n
      exact Or.inr (by omega)
  exact ⟨P,I,fun i=>rare _ (by rw [star_axis]; exact edge_wt e i),
    fun i j ne=>by rw [←map_add]; apply rare; rw [map_add,star_axis,star_axis]; exact pair_edge_wt e i j ne⟩
end Binary57.TenComplement
