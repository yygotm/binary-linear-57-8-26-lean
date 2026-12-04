import Binary57.SevenThree
import Binary57.SevenFour
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def checkAxis4 (i:Fin 3):Fin 6:=i.castAdd 3
def freeAxis4 (i:Fin 3):Fin 6:=i.natAdd 3
def checkCol4 (i:Fin 3):Fin 7:=(checkAxis4 i).castSucc
def freeCol4 (i:Fin 3):Fin 7:=(freeAxis4 i).castSucc
def checkLast4:Fin 7:=6

def blockAxis (f:Fin 3→Fin 6) (i:Fin 3):Word 6:=unit 6 (f i)

theorem block_dots (J:Word 6≃ₗ[F] Word 6) (m:D.nConst=7)
    (hr:Module.finrank F (radical C)=2) (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x) :
    let col := fun i=>D.markedAt m (p i)
    (∀ i:Fin 7,∀ v:Word 6,D.quotientPair (col i) (J v)=code 4 v i) ∧
    (∀ a:Word 6,∀ z:Word 6,(∀ i:Fin 6,D.quotientPair a (J (unit 6 i))=
        D.quotientPair z (J (unit 6 i)))→a=z) := by
  dsimp only
  refine ⟨fun i v=>?_,fun a z eq=>?_⟩
  · have h:=congrFun (law v) i
    change D.siteEval m (J v) (p i)=_ at h
    rwa [D.markedAt_eval m hr] at h
  · apply D.quotientPair_inj hr
    apply LinearMap.ext; intro t
    obtain ⟨x,rfl⟩:=J.surjective t
    conv_lhs => rw [←decompose x]
    conv_rhs => rw [←decompose x]
    simp only [map_sum,map_smul,eq]

theorem block_marks_relation {J:Word 6≃ₗ[F] Word 6} (m:D.nConst=7)
    (hr:Module.finrank F (radical C)=2) (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x) :
    D.markedAt m (p checkLast4)=∑ i:Fin 3,D.markedAt m (p (checkCol4 i)) := by
  obtain ⟨f,det⟩:=block_dots D J m hr p law
  apply det
  intro i
  simp only [f,map_sum,LinearMap.sum_apply]
  exact (by decide : ∀ j:Fin 6,code 4 (unit 6 j) checkLast4=
    ∑ i:Fin 3,code 4 (unit 6 j) (checkCol4 i)) i

theorem block_mark_basis {J:Word 6≃ₗ[F] Word 6} (m:D.nConst=7)
    (hr:Module.finrank F (radical C)=2) (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x) :
    Function.Bijective (combinePoints (fun i:Fin 6=>D.markedAt m (p i.castSucc))) := by
  obtain ⟨f,det⟩:=block_dots D J m hr p law
  let L:=combinePoints (fun i:Fin 6=>D.markedAt m (p i.castSucc))
  have h (a:Word 6) (i:Fin 6):D.quotientPair (L a) (J (unit 6 i))=a i:=by
    rw [D.eval_combine]
    change dot a (fun j:Fin 6=>D.quotientPair (D.markedAt m (p j.castSucc)) (J (unit 6 i)))=_
    simp only [f,code_front]
    exact (by decide +kernel : ∀ a:Word 6,∀ i:Fin 6,dot a (unit 6 i)=a i) a i
  refine ⟨fun a b eq=>funext fun i=>(h a i).symm.trans ((congrArg (fun u=>D.quotientPair u (J (unit 6 i))) eq).trans (h b i)),?_⟩
  intro z
  let a:Word 6:=fun i=>D.quotientPair z (J (unit 6 i))
  exact ⟨a,det _ _ (h a)⟩

def blockSum (f:Fin 3→Fin 6):Word 6:=∑ i:Fin 3,unit 6 (f i)

theorem block_sum_rad (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=7)
    {J:Word 6≃ₗ[F] Word 6} (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x)
    (f:Fin 3→Fin 6) (hf:f=checkAxis4 ∨ f=freeAxis4) :
    D.qBase (J (blockSum f))=0 ∧ (∀ i,D.quotientPair (J (blockSum f)) (J (blockAxis f i))=0) := by
  have w (x:Word 6):wt (D.siteEval m (J x))=wt (code 4 x):=by rw [←law,wt_perm]
  have ax (i:Fin 3):D.qBase (J (blockAxis f i))=1:=by
    have t : ∀ j:Fin 3,blockAxis f j≠0 ∧ wt (code 4 (blockAxis f j))≤2:=by
      rcases hf with e|e <;> rw [e] <;> decide
    exact D.seven_low_words m hk hd ev (by omega) _ (J.map_ne_zero_iff.mpr (t i).1)
      ((w _).trans_le (t i).2)
  have p (i j:Fin 3):D.quotientPair (J (blockAxis f i)) (J (blockAxis f j))=if i=j then 0 else 1:=by
    by_cases g:i=j
    · subst j; rw [if_pos rfl]; exact Symplectic.alternating ev (D.word (J (blockAxis f i)) 0)
    · rw [if_neg g]
      have t : ∀ i j:Fin 3,i≠j →
          blockAxis f i+blockAxis f j≠0 ∧ wt (code 4 (blockAxis f i+blockAxis f j))≤2:=by
        rcases hf with e|e <;> rw [e] <;> decide
      have s := D.seven_low_words m hk hd ev (by omega) _ (J.map_ne_zero_iff.mpr (t i j g).1)
        ((w _).trans_le (t i j g).2)
      rw [map_add,D.base_add_symm ev,ax,ax,CharTwo.add_self_eq_zero,zero_add] at s
      exact s
  have eq:J (blockSum f)=∑ i:Fin 3,J (blockAxis f i):=map_sum J _ _
  refine ⟨?_,fun i=>?_⟩
  · rw [eq,Fin.sum_univ_three]
    simp only [D.base_add_symm ev,ax,map_add,LinearMap.add_apply,p]
    decide
  · rw [eq]
    simp only [map_sum,LinearMap.sum_apply,p]
    exact (by decide : ∀ j:Fin 3,(∑ i:Fin 3,if i=j then (0:F) else 1)=0) i
end Binary57.Chart.SevenEval
