import Binary57.TenStar
namespace Binary57.TenComplement
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem singular_three (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (P:Word 3→ₗ[F] Word 6) (inj:Function.Injective P)
    (one:∀ i:Fin 3,D.qBase (P (unit 3 i))=0)
    (two:∀ i j:Fin 3,i≠j→D.qBase (P (unit 3 i)+P (unit 3 j))=0) : False := by
  let e (i:Fin 3):Word 6:=P (unit 3 i)
  have ort (i j:Fin 3):D.quotientPair (e i) (e j)=0:=by
    by_cases z:i=j
    · subst j; exact Symplectic.alternating ev (D.word (e i) 0)
    · have a:=D.base_add_symm ev (e i) (e j)
      rw [show D.qBase (e i)=0 from one i,show D.qBase (e j)=0 from one j,zero_add,zero_add] at a
      exact a.symm.trans (two i j z)
  have sing (x:Word 3):D.qBase (P x)=0:=by
    have hx:P x=∑ i:Fin 3,x i • e i:=by
      conv_lhs => rw [←Isotropic.decompose x]
      simp only [map_sum,map_smul,e]
    rw [hx]
    have goal (S:Finset (Fin 3)):D.qBase (∑ i∈S,x i • e i)=0:=by
      classical
      induction S using Finset.induction_on with
      | empty => simp [qBase,halfBit]
      | insert a S na IH =>
        rw [Finset.sum_insert na,D.base_add_symm ev,IH,add_zero]
        have part:D.qBase (x a • e a)=0:=by
          rcases Binary60.Low.bitCases (x a) with z|z
          · rw [z,zero_smul]; simp [qBase,halfBit]
          · rw [z,one_smul]; exact one a
        rw [part,zero_add,map_smul,LinearMap.smul_apply,map_sum]
        have kill (i:Fin 3):D.quotientPair (e a) (x i • e i)=0:=by rw [map_smul,ort,smul_zero]
        simp only [kill,Finset.sum_const_zero,smul_zero]
    exact goal Finset.univ
  letI : Fintype (↥P.range) := Subtype.fintype _
  have upper:=D.elliptic_singular_size hk ev br hr P.range (by
    rintro ⟨x,⟨y,rfl⟩⟩
    exact sing y)
  have n:Module.finrank F P.range=3:=(LinearMap.finrank_range_of_inj inj).trans (Module.finrank_fin_fun F)
  rw [Module.card_eq_pow_finrank (K:=F),n] at upper
  exact (by decide : ¬ Fintype.card F ^ 3 ≤ 4) upper

theorem card_le_three (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (T:Word 6→ₗ[F] Word 10) (inj:Function.Injective T)
    (cap:∀ x,wt (T x)≤8)
    (sing:∀ x,wt (T x)=2 ∨ wt (T x)=8→D.qBase x=0)
    (Q:Word 10→ₗ[F] Word 3) (ker:Q.ker=(addOne T).range) (u:Word 3) :
    (Finset.univ.filter (fun i:Fin 10=>Q (unit 10 i)=u)).card≤3 := by
  by_contra! many
  let B:Finset (Fin 10):=Finset.univ.filter (fun i=>Q (unit 10 i)=u)
  change 3<B.card at many
  obtain ⟨S,sub,four⟩:=Finset.exists_subset_card_eq (show 4≤B.card by omega)
  have sc:Fintype.card (↥S)=4:=by rwa [Fintype.card_coe]
  let φ:Fin 4≃↥S:=(Fintype.equivFinOfCardEq sc).symm
  let f:Fin 4↪Fin 10:=⟨fun i=>(φ i).val,fun i j e=>φ.injective (Subtype.ext e)⟩
  have mark (i:Fin 4):Q (unit 10 (f i))=u:=(Finset.mem_filter.mp (sub (φ i).property)).2
  obtain ⟨P,I,h1,h2⟩:=projection T inj cap Q ker f (fun i=>(mark i.castSucc).trans (mark 3).symm)
  exact singular_three D hk ev br hr P I (fun i=>sing _ (h1 i)) (fun i j ne=>sing _ (h2 i j ne))

end Binary57.TenComplement
