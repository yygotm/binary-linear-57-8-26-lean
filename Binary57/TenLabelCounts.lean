import Binary57.TenBlocks
namespace Binary57.TenComplement
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

theorem parity_hyperplane (l:Word 3→ₗ[F] F) (nz:l≠0) :
    Fintype.card {x:Word 3 // l x=1}=4 := by
  have nl:l.toAddMonoidHom≠0:=fun k=>nz (LinearMap.ext fun x=>by
    exact (DFunLike.congr_fun k x : l.toAddMonoidHom x=(0:Word 3→+F) x))
  have e:=char_sum l.toAddMonoidHom
  rw [if_neg nl] at e
  have row (x:Word 3):sign (l x)=1-2*(if l x=1 then (1:ℤ) else 0):=
    (by decide : ∀ b:F,sign b=1-2*(if b=1 then (1:ℤ) else 0)) _
  change (∑ x:Word 3, sign (l x))=0 at e
  simp only [row,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,show Fintype.card (Word 3)=8 by decide] at e
  rw [Fintype.card_subtype]
  omega

theorem counts_and_sum (Q:Word 10→ₗ[F] Word 3) (l:Word 3→ₗ[F] F) (par:l.comp Q=parity)
    (ker:Q one=0) (f:Fin 4≃{x:Word 3 // l x=1}) :
    let a (i:Fin 4):ℕ:=(Finset.univ.filter (fun j:Fin 10=>Q (unit 10 j)=(f i).val)).card
    (∑ i,a i)=10 ∧ (∑ i,(a i:F) • (f i).val)=0 := by
  let L (j:Fin 10):{x:Word 3 // l x=1}:=⟨Q (unit 10 j),by
    have e:=DFunLike.congr_fun par (unit 10 j)
    change l (Q (unit 10 j))=parity (unit 10 j) at e
    have v:∀ j:Fin 10,parity (unit 10 j)=1:=by decide +kernel
    exact e.trans (v j)⟩
  let g (j:Fin 10):Fin 4:=f.symm (L j)
  have ph (i:Fin 4) (j:Fin 10):Q (unit 10 j)=(f i).val ↔ g j=i:=by
    constructor
    · intro e; exact f.symm_apply_eq.mpr (Subtype.ext e)
    · intro e; exact congrArg Subtype.val (f.symm_apply_eq.mp e)
  let A (i:Fin 4):Finset (Fin 10):=Finset.univ.filter (fun j=>g j=i)
  have Aeq (i:Fin 4):(Finset.univ.filter (fun j:Fin 10=>Q (unit 10 j)=(f i).val))=A i:=
    Finset.filter_congr (fun j _=>ph i j)
  simp only [Aeq]
  have count:∑ i:Fin 4,(A i).card=10:=by
    simp only [A,Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  refine ⟨count,?_⟩
  have sumAll:∑ j:Fin 10,unit 10 j=one:=by
    funext t; simp [one,unit,Finset.sum_apply,Pi.single_apply]
  have norm (j:Fin 10):(f (g j)).val=Q (unit 10 j):=congrArg Subtype.val (f.apply_symm_apply _)
  have e:(∑ i:Fin 4,(A i).card • (f i).val)=∑ j:Fin 10,Q (unit 10 j):=by
    simp only [←Finset.sum_const,A,Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _=>by simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,norm])
  rw [←map_sum,sumAll,ker] at e
  have cast (n:ℕ) (x:Word 3):(n:F) • x=n • x:=by
    exact Nat.cast_smul_eq_nsmul F n x
  simpa only [cast] using e

theorem label_counts (a:Fin 4→ℕ) (cap:∀ i,a i≤3) (tot:(∑ i,a i)=10)
    (v:Fin 4→Word 3) (inj:Function.Injective v) (sum:(∑ i,(a i:F) • v i)=0) :
    ∃ i:Fin 4,a i=1 ∧ ∀ j:Fin 4,j≠i→a j=3 := by
  have positive (i:Fin 4):1≤a i:=by
    have t:=Finset.sum_erase_add (s:=Finset.univ) a (Finset.mem_univ i)
    have s:=Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _=>cap j)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at s
    omega
  have single:∃ i,a i=1:=by
    by_contra! n
    have lower (i:Fin 4):2≤a i:=by have t:=positive i; have e:=n i; omega
    let B:Finset (Fin 4):=Finset.univ.filter (fun i=>a i=3)
    have e (i:Fin 4):a i=2+(if i∈B then 1 else 0):=by
      have t:=lower i
      have u:=cap i
      rcases (show a i=2 ∨ a i=3 by omega) with z|z <;> simp [B,z]
    have bc:(∑ i:Fin 4,(if i∈B then (1:ℕ) else 0))=B.card:=by
      have eq:(Finset.univ.filter (fun i=>i∈B))=B:=by ext; simp
      rw [←Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one]
      rfl
    rw [Finset.sum_congr rfl (fun i _=>e i),Finset.sum_add_distrib,bc,Finset.sum_const,
      nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at tot
    have cb:B.card=2:=by omega
    obtain ⟨i,j,hij,eq⟩:=Finset.card_eq_two.mp cb
    have sign (i:Fin 4):(a i:F) • v i=if i∈B then v i else 0:=by
      rw [e,Nat.cast_add,(by decide : ((2:ℕ):F)=0),zero_add]
      by_cases h:i∈B <;> simp [h]
    simp only [sign,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,eq,Finset.sum_pair hij] at sum
    exact hij (inj ((add_eq_zero_iff_eq _ _).mp sum))
  obtain ⟨i,mi⟩:=single
  refine ⟨i,mi,fun j ne=>?_⟩
  have ti:=Finset.sum_erase_add (s:=Finset.univ) a (Finset.mem_univ i)
  have mj:j∈Finset.univ.erase i:=Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have tj:=Finset.sum_erase_add (s:=Finset.univ.erase i) a mj
  have s:=Finset.sum_le_sum (s:=(Finset.univ.erase i).erase j) (fun k _=>cap k)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem mj,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at s
  have capJ:=cap j
  omega

theorem ten_labels (C:BinaryCode 57) (D:Chart C 6 2)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (T:Word 6→ₗ[F] Word 10) (inj:Function.Injective T) (cap:∀ x,wt (T x)≤8)
    (even:∀ x,2∣wt (T x)) (sing:∀ x,wt (T x)=2 ∨ wt (T x)=8→D.qBase x=0) :
    ∃ (Q:Word 10→ₗ[F] Word 3) (l:Word 3→ₗ[F] F) (f:Fin 4≃{x:Word 3 // l x=1}) (i:Fin 4),
      Q.ker=(addOne T).range ∧ l.comp Q=parity ∧
      (Finset.univ.filter (fun j:Fin 10=>Q (unit 10 j)=(f i).val)).card=1 ∧
      ∀ k:Fin 4,k≠i→(Finset.univ.filter (fun j:Fin 10=>Q (unit 10 j)=(f k).val)).card=3 := by
  obtain ⟨Q,l,ker,par,nz⟩:=adjunction T inj cap even
  let f:Fin 4≃{x:Word 3 // l x=1}:=(Fintype.equivFinOfCardEq (parity_hyperplane l nz)).symm
  have oneM:one∈(addOne T).range:=⟨(0,1),by rw [addOne_apply,map_zero,one_smul,zero_add]⟩
  have q0:Q one=0:=LinearMap.mem_ker.mp (ker.symm ▸ oneM)
  obtain ⟨a,b⟩:=counts_and_sum Q l par q0 f
  have h (i:Fin 4): (Finset.univ.filter (fun j:Fin 10=>Q (unit 10 j)=(f i).val)).card≤3 :=
    card_le_three D hk ev br hr T inj cap sing Q ker (f i).val
  have I:Function.Injective (fun i:Fin 4=>(f i).val):=Subtype.val_injective.comp f.injective
  obtain ⟨i,h1,h3⟩:=label_counts _ h a _ I b
  exact ⟨Q,l,f,i,ker,par,h1,h3⟩
end Binary57.TenComplement
