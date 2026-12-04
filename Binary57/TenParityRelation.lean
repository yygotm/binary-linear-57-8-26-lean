import Binary57.TenLabelCounts
namespace Binary57.TenComplement
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1350000

 

theorem equal_parities (l:Word 3→ₗ[F] F) (f:Fin 4→Word 3) (inj:Function.Injective f)
    (one:∀ i,l (f i)=1) (p:Fin 4→F) (sum:(∑ i,p i • f i)=0) :
    ∀ i,p i=p 0 := by
  let S:Finset (Fin 4):=Finset.univ.filter (fun i=>p i=1)
  have a:=congrArg l sum
  rw [map_sum,map_zero] at a
  simp only [map_smul,one,smul_eq_mul,mul_one] at a
  have expr (i:Fin 4):p i=if i∈S then 1 else 0:=by
    rcases Binary60.Low.bitCases (p i) with e|e <;> simp [S,e]
  have pa:(S.card:F)=0:=by
    simp only [expr,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul,mul_one] at a
    exact a
  have ev:= (ZMod.natCast_eq_zero_iff _ 2).mp pa
  have cap:S.card≤4:=(Finset.card_le_card (Finset.subset_univ S)).trans_eq (by decide)
  rcases (show S.card=0 ∨ S.card=2 ∨ S.card=4 by omega) with z|t|f4
  · have e:S=∅:=Finset.card_eq_zero.mp z
    intro i
    rw [expr i,expr 0,e]
    simp
  · obtain ⟨i,j,n,ij⟩:=Finset.card_eq_two.mp t
    simp only [expr,ite_smul,one_smul,zero_smul,←Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,ij,Finset.sum_pair n] at sum
    exact (n (inj ((add_eq_zero_iff_eq _ _).mp sum))).elim
  · have e:S=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [f4]; decide)
    intro i
    rw [expr i,expr 0,e]
    simp

def labels (Q:Word 10→ₗ[F] Word 3) (l:Word 3→ₗ[F] F) (par:l.comp Q=parity)
    (f:Fin 4≃{x:Word 3 // l x=1}) (j:Fin 10):Fin 4:=
  f.symm ⟨Q (unit 10 j),by
    have e:=DFunLike.congr_fun par (unit 10 j)
    change l (Q (unit 10 j))=parity (unit 10 j) at e
    exact e.trans ((by decide : ∀ j:Fin 10,parity (unit 10 j)=1) j)⟩

theorem label_point (Q:Word 10→ₗ[F] Word 3) (l:Word 3→ₗ[F] F) (par:l.comp Q=parity)
    (f:Fin 4≃{x:Word 3 // l x=1}) (j:Fin 10):(f (labels Q l par f j)).val=Q (unit 10 j):=
  congrArg Subtype.val (f.apply_symm_apply _)

theorem block_parity_equal (Q:Word 10→ₗ[F] Word 3) (l:Word 3→ₗ[F] F) (par:l.comp Q=parity)
    (f:Fin 4≃{x:Word 3 // l x=1}) (x:Word 10) (hx:Q x=0) :
    ∀ i j:Fin 4,
      (∑ k∈Finset.univ.filter (fun k:Fin 10=>labels Q l par f k=i),x k)=
      ∑ k∈Finset.univ.filter (fun k:Fin 10=>labels Q l par f k=j),x k := by
  let v (i:Fin 4):Word 3:=(f i).val
  let p (i:Fin 4):F:=∑ k∈Finset.univ.filter (fun k:Fin 10=>labels Q l par f k=i),x k
  have point (k:Fin 10):v (labels Q l par f k)=Q (unit 10 k):=label_point Q l par f k
  have eq:(∑ i,p i • v i)=Q x:=by
    unfold p
    simp only [Finset.sum_smul,Finset.sum_filter,ite_smul,zero_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,point]
    rw [←Isotropic.decompose x,map_sum]
    simp only [map_smul]
    rw [Isotropic.decompose]
  rw [hx] at eq
  have h:=equal_parities l v (Subtype.val_injective.comp f.injective) (fun i=>(f i).property) p eq
  exact fun i j=>(h i).trans (h j).symm

end Binary57.TenComplement
