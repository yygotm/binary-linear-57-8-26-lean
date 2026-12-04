import Binary57.PlaneCharacter
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1350000

private def starTable (a b c d e f:F):Fin 5→Word 5:=
  ![![0,1,1,1,1],![1,0,a,b,c],![1,a,0,d,e],![1,b,d,0,f],![1,c,e,f,0]]

 
private theorem six_bits : ∀ a b c d e f:F,
    1+a+b+c=0 → 1+a+d+e=0 → 1+b+d+f=0 → 1+c+e+f=0 →
    1+a+b+c+d+e+f=0 → ∃ i j:Fin 5,i≠j ∧ ∀ l,starTable a b c d e f i l=starTable a b c d e f j l:=by
  decide +kernel

theorem five_gram_not_single {C:BinaryCode 57} (D:Chart C 6 2) (ev:∀ x:C,2∣wt x.val)
    (v:Fin 5→Word 6) (sum:∑ i,v i=0)
    (q:∀ i,D.qBase (v i)=if i=0 then 1 else 0)
    (center:∀ j,j≠0 → D.quotientPair (v 0) (v j)=1)
    (inj:Function.Injective (fun i j:Fin 5=>D.quotientPair (v i) (v j))):False:=by
  let B:=D.quotientPair
  let G:=fun i j:Fin 5=>B (v i) (v j)
  have diag (i:Fin 5):G i i=0:=Symplectic.alternating ev _
  have flip (i j:Fin 5):G i j=G j i:=dot_comm _ _
  let T:=starTable (G 1 2) (G 1 3) (G 1 4) (G 2 3) (G 2 4) (G 3 4)
  have rep (i j:Fin 5):G i j=T i j:=by
    have first (j:Fin 5) (nz:j≠0):G 0 j=1:=center j nz
    have last (i:Fin 5) (nz:i≠0):G i 0=1:=(flip i 0).trans (first i nz)
    fin_cases i <;> fin_cases j
    · exact diag 0
    · exact first 1 (by decide)
    · exact first 2 (by decide)
    · exact first 3 (by decide)
    · exact first 4 (by decide)
    · exact last 1 (by decide)
    · exact diag 1
    · rfl
    · rfl
    · rfl
    · exact last 2 (by decide)
    · exact flip 2 1
    · exact diag 2
    · rfl
    · rfl
    · exact last 3 (by decide)
    · exact flip 3 1
    · exact flip 3 2
    · exact diag 3
    · rfl
    · exact last 4 (by decide)
    · exact flip 4 1
    · exact flip 4 2
    · exact flip 4 3
    · exact diag 4
  have row (i:Fin 5):∑ j,T i j=0:=by
    simp_rw [←rep]; change ∑ j,(B (v i)) (v j)=0; rw [←map_sum,sum,map_zero]
  have expand (i:Fin 5):T i 0+(T i 1+(T i 2+(T i 3+(T i 4+0))))=0:=by
    have e:=row i; simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at e; exact e
  have r1:=expand 1; have r2:=expand 2; have r3:=expand 3; have r4:=expand 4
  change 1+(0+((G 1 2)+((G 1 3)+((G 1 4)+0))))=0 at r1
  change 1+((G 1 2)+(0+((G 2 3)+((G 2 4)+0))))=0 at r2
  change 1+((G 1 3)+((G 2 3)+(0+((G 3 4)+0))))=0 at r3
  change 1+((G 1 4)+((G 2 4)+((G 3 4)+(0+0))))=0 at r4
  have sum':v 0+(v 1+(v 2+(v 3+v 4)))=0:=by simpa [Fin.sum_univ_succ] using sum
  have vals:=congrArg D.qBase sum'
  rw [show D.qBase 0=0 by simp [qBase,halfBit]] at vals
  simp only [D.base_add ev,map_add,LinearMap.add_apply,q] at vals
  change (if (0:Fin 5)=0 then (1:F) else 0)+_+_=0 at vals
  have b (i j:Fin 5):D.quotientPair (v i) (v j)=T i j:=rep i j
  simp only [b] at vals
  norm_num [T,starTable] at vals
  have dedup:=six_bits (G 1 2) (G 1 3) (G 1 4) (G 2 3) (G 2 4) (G 3 4)
      (by linear_combination r1) (by linear_combination r2) (by linear_combination r3) (by linear_combination r4) (by linear_combination (norm := (ring_nf <;> decide)) vals)
  obtain ⟨i,j,ne,eq⟩:=dedup; apply ne; apply inj; funext a; exact (rep i a).trans ((eq a).trans (rep j a).symm)
end Binary57.Chart
