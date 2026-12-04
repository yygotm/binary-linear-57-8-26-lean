import Binary57.IsotropicSplit
namespace Binary57.SevenLayer
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
def X:Finset (Word 7):=Finset.univ.filter (fun x=>wt x=3)
def U (i j:Fin 7):=Isotropic.unit 7 i+Isotropic.unit 7 j
def mixed (i j:Fin 7):=X.filter (fun x=>x i≠x j)
theorem size : X.card=35 := by decide +kernel
theorem mixed_size (i j:Fin 7) (ne:i≠j) : (mixed i j).card=20 :=
  (by decide +kernel : ∀ i j:Fin 7,i≠j → (mixed i j).card=20) i j ne
theorem mixed_swap (i j:Fin 7) (x:Word 7) (m:x∈mixed i j) : x+U i j∈mixed i j := by
  have a:=Finset.mem_filter.mp m
  have ne : i≠j := by rintro rfl; exact a.2 rfl
  have v (k:Fin 7) : (x+U i j) k=x (Equiv.swap i j k) := by
    by_cases h:k=i
    · subst k; simp [U,Isotropic.unit,Pi.single_apply,ne,ne.symm]; exact (by decide : ∀ a b:F,a≠b → a+1=b) _ _ a.2
    by_cases t:k=j
    · subst k; simp [U,Isotropic.unit,Pi.single_apply,ne,ne.symm]; exact (by decide : ∀ a b:F,a≠b → b+1=a) _ _ a.2
    · simp [U,Isotropic.unit,Pi.single_apply,h,t,Equiv.swap_apply_of_ne_of_ne h t]
  apply Finset.mem_filter.mpr; constructor
  · apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    change wt (x+U i j)=3
    calc wt (x+U i j)=∑ k,(x (Equiv.swap i j k)).val:=by simp only [wt,norm_eq_sum,v]
         _=wt x:=(Equiv.sum_comp (Equiv.swap i j) (fun k=>(x k).val)).trans (norm_eq_sum x).symm
         _=3:=(Finset.mem_filter.mp a.1).2
  · rw [v,v,Equiv.swap_apply_left,Equiv.swap_apply_right]; exact a.2.symm

 

theorem check_cap (L:Word 7 →ₗ[F] F) (ne:L≠0) : (X.filter (fun x=>L x=0)).card≤25 := by
  let c (i:Fin 7):=L (Isotropic.unit 7 i)
  have formula (x:Word 7) : L x=∑ i,x i*c i := by
    have h:=congrArg L (Isotropic.decompose x)
    simpa only [map_sum,map_smul,smul_eq_mul,c] using h.symm
  by_cases split:∃ i j,c i≠c j
  · obtain ⟨i,j,v⟩:=split
    let V:=mixed i j
    let S:=V.filter (fun x=>L x=0)
    let T:=S.map (Equiv.addRight (U i j)).toEmbedding
    have val:L (U i j)=1:=by rw [U,map_add]; exact (by decide : ∀ a b:F,a≠b → a+b=1) _ _ v
    have sub:T⊆V\S:=by
      intro x mx; obtain ⟨y,my,rfl⟩:=Finset.mem_map.mp mx; have b:=Finset.mem_filter.mp my
      apply Finset.mem_sdiff.mpr; refine ⟨mixed_swap i j y b.1,?_⟩
      intro h; have z: L (y+U i j)=0:=(Finset.mem_filter.mp h).2
      rw [map_add,b.2,val,zero_add] at z; exact one_ne_zero z
    have cap:=Finset.card_le_card sub
    rw [show T.card=S.card from Finset.card_map _,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at cap
    have rest:X.filter (fun x=>L x=0)⊆S∪(X\V):=by
      intro x hx; have h:=Finset.mem_filter.mp hx; by_cases m:x∈V
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,h.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h.1,m⟩)
    have a:=Finset.card_le_card rest
    have b:=Finset.card_union_le S (X\V)
    have vb:V⊆X:=Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset vb,size] at b
    change S.card≤V.card-S.card at cap
    have n:V.card=20:=mixed_size i j (fun h=>v (congrArg c h)); omega
  · push_neg at split
    have one:∀ i,c i=1:=by
      intro i; apply (Binary60.Low.bitCases _).resolve_left; intro h
      apply ne; apply LinearMap.ext; intro x; rw [formula]; simp [show ∀ j,c j=0 from fun j=>(split j i).trans h]
    have no : X.filter (fun x=>L x=0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro x hx
      obtain ⟨mx,zero⟩:=Finset.mem_filter.mp hx
      have val:wt x=3:=(Finset.mem_filter.mp mx).2
      have sum:(∑ i,x i)=(wt x:F):=by simp [wt,norm_eq_sum]
      rw [formula] at zero; simp only [one,mul_one] at zero; rw [sum,val] at zero; exact (by decide : (3:F)≠0) zero
    rw [no]; decide
end Binary57.SevenLayer
