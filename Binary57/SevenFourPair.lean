import Binary57.SevenFourBlocks
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem blockGram (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=7)
    {J:Word 6≃ₗ[F] Word 6} (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x)
    (f:Fin 3→Fin 6) (hf:f=checkAxis4 ∨ f=freeAxis4) :
    ∀ i j:Fin 3,D.quotientPair (J (blockAxis f i)) (J (blockAxis f j))=if i=j then 0 else 1 := by
  have w (x:Word 6):wt (D.siteEval m (J x))=wt (code 4 x):=by rw [←law,wt_perm]
  have ax (i:Fin 3):D.qBase (J (blockAxis f i))=1:=by
    have t : ∀ j:Fin 3,blockAxis f j≠0 ∧ wt (code 4 (blockAxis f j))≤2:=by
      rcases hf with e|e <;> rw [e] <;> decide
    exact D.seven_low_words m hk hd ev (by omega) _ (J.map_ne_zero_iff.mpr (t i).1)
      ((w _).trans_le (t i).2)
  intro i j
  by_cases g:i=j
  · subst j; rw [if_pos rfl]; exact Symplectic.alternating ev (D.word (J (blockAxis f i)) 0)
  · rw [if_neg g]
    have t : ∀ i j:Fin 3,i≠j →
        blockAxis f i+blockAxis f j≠0 ∧ wt (code 4 (blockAxis f i+blockAxis f j))≤2:=by
      rcases hf with e|e <;> rw [e] <;> decide
    have s:=D.seven_low_words m hk hd ev (by omega) _ (J.map_ne_zero_iff.mpr (t i j g).1)
      ((w _).trans_le (t i j g).2)
    rw [map_add,D.base_add_symm ev,ax,ax,CharTwo.add_self_eq_zero,zero_add] at s
    exact s

theorem in_block {f g:Fin 3→Fin 6} (s:(f=checkAxis4 ∧ g=freeAxis4) ∨ (f=freeAxis4 ∧ g=checkAxis4))
    (y:Word 6) (h:∀ i:Fin 3,y (g i)=0) :
    y=∑ i:Fin 3,(y (f i)) • blockAxis f i := by
  have r:∀ y:Word 6,(∀ i:Fin 3,y (checkAxis4 i)=0)→y=∑ i:Fin 3,y (freeAxis4 i) • blockAxis freeAxis4 i:=by decide +kernel
  have q:∀ y:Word 6,(∀ i:Fin 3,y (freeAxis4 i)=0)→y=∑ i:Fin 3,y (checkAxis4 i) • blockAxis checkAxis4 i:=by decide +kernel
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact q y h
  · exact r y h

theorem block_dual_rad {J:Word 6≃ₗ[F] Word 6} (m:D.nConst=7)
    (hr:Module.finrank F (radical C)=2) (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x)
    {f g:Fin 3→Fin 6} (s:(f=checkAxis4 ∧ g=freeAxis4) ∨ (f=freeAxis4 ∧ g=checkAxis4))
    (gram:∀ i j:Fin 3,D.quotientPair (J (blockAxis f i)) (J (blockAxis f j))=if i=j then 0 else 1)
    (z:Word 6) (a:∀ i:Fin 3,D.quotientPair (D.markedAt m (p (g i).castSucc)) z=0)
    (b:∀ i:Fin 3,D.quotientPair z (J (blockAxis f i))=0) :
    z=0 ∨ z=J (blockSum f) := by
  obtain ⟨o,_⟩:=block_dots D J m hr p law
  let y:=J.symm z
  have ji:J y=z:=J.apply_symm_apply _
  have e (i:Fin 3):y (g i)=0:=by
    have t:=o (g i).castSucc y
    rw [ji,a,code_front] at t
    exact t.symm
  have eq:=in_block s y e
  have decom:z=∑ i:Fin 3,y (f i) • J (blockAxis f i):=by
    rw [←ji]
    conv_lhs => rw [eq]
    simp only [map_sum,map_smul]
  have same (i:Fin 3): (∑ j:Fin 3,y (f j)*(if j=i then 0 else 1))=0:=by
    have t:=b i
    conv_lhs at t => rw [decom]
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,gram] using t
  have eq : (∀ i:Fin 3,y (f i)=0) ∨ (∀ i:Fin 3,y (f i)=1):=
    (by decide : ∀ a:Word 3,(∀ i:Fin 3,(∑ j:Fin 3,a j*(if j=i then 0 else 1))=0)→
      (∀ i,a i=0) ∨ (∀ i,a i=1)) _ same
  rw [decom]
  rcases eq with v|v
  · exact Or.inl (by simp [v])
  · exact Or.inr (by simp only [v,one_smul,blockSum,map_sum,blockAxis])
end Binary57.Chart.SevenEval
