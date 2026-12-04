import Binary57.TenSplitQuadratic
import Binary57.ExcessEvaluation
namespace Binary57.TenComplement.Split
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def compMap (i:Fin 3):Word 2→ₗ[F] Triple where
  toFun:=component i
  map_add' _ _:=by funext j k; by_cases he:j=i <;> simp [component,he]
  map_smul' _ _:=by funext j k; by_cases he:j=i <;> simp [component,he]

theorem decomposition (x:Triple):x=compMap 0 (x 0)+compMap 1 (x 1)+compMap 2 (x 2):=by
  funext i j
  fin_cases i <;> simp [compMap,component,Pi.add_apply]

def transfers (a b:Word 2≃ₗ[F] Word 2) : Triple≃ₗ[F] Triple where
  toFun x := ![x 0,a (x 1),b (x 2)]
  invFun x := ![x 0,a.symm (x 1),b.symm (x 2)]
  left_inv x := by funext i; fin_cases i <;> change _=x _ <;> first | rfl | exact a.symm_apply_apply _ | exact b.symm_apply_apply _
  right_inv x := by funext i; fin_cases i <;> change _=x _ <;> first | rfl | exact a.apply_symm_apply _ | exact b.apply_symm_apply _
  map_add' x y := by funext i; fin_cases i <;> first | rfl | exact a.map_add _ _ | exact b.map_add _ _
  map_smul' s x := by funext i; fin_cases i <;> first | rfl | exact a.map_smul s _ | exact b.map_smul s _

def swap : Triple ≃ₗ[F] Triple where
  toFun x:=![x 0,x 2,x 1]
  invFun x:=![x 0,x 2,x 1]
  left_inv x:=by funext i; fin_cases i <;> rfl
  right_inv x:=by funext i; fin_cases i <;> rfl
  map_add' x y:=by funext i; fin_cases i <;> rfl
  map_smul' r x:=by funext i; fin_cases i <;> rfl

theorem transfers_counts (a b:Word 2≃ₗ[F] Word 2) (x:Triple):
    countBlocks (transfers a b x)=countBlocks x := by
  unfold countBlocks
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,ne_eq]
  fin_cases i
  · rfl
  · change (a (x 1)≠0) ↔ x 1≠0
    simp only [ne_eq,map_eq_zero_iff _ a.injective]
  · change (b (x 2)≠0) ↔ x 2≠0
    simp only [ne_eq,map_eq_zero_iff _ b.injective]

theorem swap_counts : ∀ x:Triple,countBlocks (swap x)=countBlocks x:=by decide +kernel

def pairLinear (k:Word 4):Word 2→ₗ[F] Word 2→ₗ[F] F where
  toFun x:=
    {toFun:=pair k x
     map_add':=fun y z=>by simp only [pair,Pi.add_apply]; ring
     map_smul':=fun t y=>by simp only [pair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring}
  map_add' x y:=by
    apply LinearMap.ext
    intro z
    change pair k (x+y) z=pair k x z+pair k y z
    simp only [pair,Pi.add_apply]
    ring
  map_smul' t x:=by
    apply LinearMap.ext
    intro z
    change pair k (t • x) z=t*pair k x z
    simp only [pair,Pi.smul_apply,smul_eq_mul]
    ring

set_option maxHeartbeats 3100000 in
theorem normalize_model (p q r:Word 4) (mt:(∑ x:Triple,(split p q r x).val)=36) :
    ∃ U:Triple≃ₗ[F] Triple,
      (∀ x,split p q r (U x)=split J J K x) ∧
      (∀ x,countBlocks (U x)=countBlocks x) ∧
      (∀ (i:Fin 3) (l:Word 2→ₗ[F] F), ∃ (j:Fin 3) (b:Word 2→ₗ[F] F),
        ∀ x,l (U x i)=b (x j)) := by
  obtain ⟨detP,detQ⟩:=mass_sum p q r mt
  let a:=adjustLinear p detP
  let b:=adjustLinear q detQ
  let U:=transfers a b
  let cross : Word 2→ₗ[F] Word 2→ₗ[F] F :=
    (pairLinear r).compl₁₂ a.toLinearMap b.toLinearMap
  obtain ⟨k,e⟩:=coefficient cross
  have coef (x y:Word 2):pair r (a x) (b y)=pair k x y:=e x y
  have form (x:Triple):split p q r (U x)=split J J k x:=by
    change pair p (x 0) (a (x 1))+pair q (x 0) (b (x 2))+pair r (a (x 1)) (b (x 2))=_
    have h1 : pair p (x 0) (a (x 1))=pair J (x 0) (x 1):=adjust_pair p _ _ detP
    have h2 : pair q (x 0) (b (x 2))=pair J (x 0) (x 2):=adjust_pair q _ _ detQ
    rw [h1,h2,coef]
    rfl
  have mm : (∑ x:Triple,(split J J k x).val)=36 := by
    let h : Triple→ℕ:=fun x=>(split p q r x).val
    have e : (∑ x:Triple,h (U x))=∑ x:Triple,h x := Equiv.sum_comp U.toEquiv h
    have n (x:Triple):h (U x)=(split J J k x).val:=congrArg ZMod.val (form x)
    simp only [n] at e
    exact e.trans mt
  have part (i:Fin 3) (l:Word 2→ₗ[F] F):
      ∃ c:Word 2→ₗ[F] F,∀ x,l (U x i)=c (x i):=by
    fin_cases i
    · exact ⟨l,fun _=>rfl⟩
    · exact ⟨l.comp a.toLinearMap,fun _=>rfl⟩
    · exact ⟨l.comp b.toLinearMap,fun _=>rfl⟩
  rcases mass_last k mm with eq|eq
  · exact ⟨U,fun x=>eq ▸ form x,transfers_counts a b,fun i l=>by
      obtain ⟨c,h⟩:=part i l
      exact ⟨i,c,h⟩⟩
  · refine ⟨swap.trans U,fun x=>?_,fun x=>(transfers_counts a b (swap x)).trans (swap_counts x),fun i l=>?_⟩
    · change split p q r (U (swap x))=_
      rw [form,eq]
      exact swap_last x
    · obtain ⟨c,h⟩:=part i l
      fin_cases i
      · exact ⟨0,c,fun x=>h (swap x)⟩
      · exact ⟨2,c,fun x=>h (swap x)⟩
      · exact ⟨1,c,fun x=>h (swap x)⟩

variable {C:BinaryCode 57} (D:Chart C 6 2)

set_option maxHeartbeats 2600000 in
theorem split_coordinates (ev:∀ x:C,2∣wt x.val)
    (P:Word 6≃ₗ[F] Triple)
    (sing:∀ j u,D.qBase (P.symm (component j u))=0):
    ∃ p q r:Word 4,∀ x,D.qBase (P.symm x)=split p q r x := by
  let L (i j:Fin 3): Word 2→ₗ[F] Word 2→ₗ[F] F :=
    (LinearMap.compl₁₂ D.quotientPair (P.symm.toLinearMap.comp (compMap i))
      (P.symm.toLinearMap.comp (compMap j)))
  obtain ⟨p,ep⟩:=coefficient (L 0 1)
  obtain ⟨q,eq⟩:=coefficient (L 0 2)
  obtain ⟨r,er⟩:=coefficient (L 1 2)
  have E (x:Triple):D.qBase (P.symm x)=split p q r x:=by
    let a:=P.symm (compMap 0 (x 0))
    let b:=P.symm (compMap 1 (x 1))
    let c:=P.symm (compMap 2 (x 2))
    have d:P.symm x=a+b+c:=by
      conv_lhs => rw [decomposition x]
      simp only [map_add,a,b,c]
    have ja:D.qBase a=0:=sing 0 (x 0)
    have jb:D.qBase b=0:=sing 1 (x 1)
    have jc:D.qBase c=0:=sing 2 (x 2)
    have sym (u v:Word 6):D.quotientPair u v=D.quotientPair v u:=dot_comm _ _
    have T1:D.qBase (a+b)=D.quotientPair a b:=by
      rw [D.base_add ev,ja,jb,zero_add,zero_add,sym b a]
    have T2:D.qBase (a+b+c)=D.quotientPair a b+D.quotientPair a c+D.quotientPair b c:=by
      rw [D.base_add ev,T1,jc,add_zero,map_add,sym c a,sym c b,add_assoc]
    have h1:D.quotientPair a b=pair p (x 0) (x 1):=ep _ _
    have h2:D.quotientPair a c=pair q (x 0) (x 2):=eq _ _
    have h3:D.quotientPair b c=pair r (x 1) (x 2):=er _ _
    rw [d,T2,h1,h2,h3,split]
  exact ⟨p,q,r,E⟩

theorem ten_split (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (P:Word 6≃ₗ[F] Triple)
    (sing:∀ j u,D.qBase (P.symm (component j u))=0) :
    ∃ S:Triple≃ₗ[F] Word 6,
      (∀ x,D.qBase (S x)=split J J K x) ∧
      (∀ x,countBlocks (P (S x))=countBlocks x) ∧
      (∀ (i:Fin 3) (l:Word 2→ₗ[F] F), ∃ (j:Fin 3) (b:Word 2→ₗ[F] F),
        ∀ x,l (P (S x) i)=b (x j)) := by
  obtain ⟨p,q,r,E⟩:=split_coordinates D ev P sing
  have g:=D.plane_gauss hk ev (Or.inr br) 0
  simp only [pk, pq,map_zero,LinearMap.zero_apply,br,show (112:ℕ)≠144 by decide,ite_false,
    show D.qBase 0=0 by simp [qBase,halfBit],show sign (0:F)=1 by decide,mul_one] at g
  have gn (x:Word 6):sign (D.qBase x)=1-2*((D.qBase x).val:ℤ):=
    (by decide : ∀ b:F,sign b=1-2*(b.val:ℤ)) _
  simp only [gn,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    show Fintype.card (Word 6)=64 by decide,←Finset.mul_sum,mul_one,←Nat.cast_sum] at g
  have m:(∑ x:Word 6,(D.qBase x).val)=36:=by omega
  have mt:(∑ x:Triple,(split p q r x).val)=36:=by
    rw [←m]
    exact Fintype.sum_equiv P.symm _ _ (fun x=>congrArg ZMod.val (E x).symm)
  obtain ⟨U,e,sz,g⟩:=normalize_model p q r mt
  refine ⟨U.trans P.symm,fun x=>(E (U x)).trans (e x),fun x=>?_,fun i l=>?_⟩
  · change countBlocks (P (P.symm (U x)))=_
    rw [P.apply_symm_apply]
    exact sz x
  · obtain ⟨j,b,h⟩:=g i l
    refine ⟨j,b,fun x=>?_⟩
    change l (P (P.symm (U x)) i)=_
    rw [P.apply_symm_apply,h]

end Binary57.TenComplement.Split
