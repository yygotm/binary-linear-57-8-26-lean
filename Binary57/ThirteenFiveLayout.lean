import Binary57.ThirteenFiveSizes
import Binary57.OddAuxRelabel

namespace Binary57.ThirteenFive
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EightOdd WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def blockId : Fin 8→Fin 4:=![0,1,1,2,2,3,3,3]
def blockBit (x:Word 8) (k:Fin 4):F:=∑ i∈Finset.univ.filter (fun i:Fin 8=>blockId i=k),x i
def fiveSpace (x:Word 8):Prop:=∀ k,blockBit x k=blockBit x 0
instance (x:Word 8):Decidable (fiveSpace x):=by unfold fiveSpace; infer_instance

theorem block_sizes (a b:Word 8) (m:(List.ofFn (checkCount a b)).Perm [1,2,2,3]):
    ∃ e:Equiv.Perm (Fin 4),∀ i,checkCount a b (e i)=(![1,2,2,3]:Fin 4→ℕ) i:=by
  let v:Fin 4→ℕ:=![1,2,2,3]
  apply Cost.match_labels v (checkCount a b)
  intro t
  have law:(List.ofFn (checkCount a b)).Perm (List.ofFn v):=m.trans (by decide)
  have count (w:Fin 4→ℕ):(Finset.univ.filter (fun i=>w i=t)).card=(List.ofFn w).count t:=by
    rw [Finset.card_filter,Fin.sum_univ_four,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ]
    simp only [List.ofFn_zero,List.count_cons,List.count_nil,beq_iff_eq]
    change (if w 0=t then 1 else 0)+(if w 1=t then 1 else 0)+(if w 2=t then 1 else 0)+(if w 3=t then 1 else 0)=_
    have e1:(Fin.succ (0:Fin 3):Fin 4)=1:=rfl
    have e2:((0:Fin 2).succ.succ:Fin 4)=2:=rfl
    have e3:((0:Fin 1).succ.succ.succ:Fin 4)=3:=rfl
    rw [e1,e2,e3]
    omega
  rw [count,count,law.count_eq]

private theorem scalar_matches (a b:Word 8) (x:Fin 8):
    colour (label a b x)=![a x,b x]:=
  (by decide +kernel : ∀ u v:F,
    colour ⟨u.val+2*v.val,by have h:=u.val_lt; have k:=v.val_lt; omega⟩=![u,v]) _ _

private theorem fixed_combinations :
    ∀ e:Equiv.Perm (Fin 4),∀ w:Word 4,
      ((∑ k,w k)=0 ∧ (∑ k,w k • colour (e k))=0)↔∀ k,w k=w 0:=by decide +kernel

theorem normalize {C:BinaryCode 57} {D:Chart C 6 2}
    (T:ExcessEvaluation D 8) (a b:Word 8)
    (checks:∀ x:Word 8,x∈T.eval.range↔dot fullEight x=0∧dot a x=0∧dot b x=0)
    (m:(List.ofFn (checkCount a b)).Perm [1,2,2,3]):
    ∃ p:Equiv.Perm (Fin 8),∀ x:Word 8,x∈T.eval.range↔fiveSpace (Cost.permute p x):=by
  obtain ⟨e,h⟩:=block_sizes a b m
  have rhs (k:Fin 4):((Finset.univ:Finset (Fin 8)).filter (fun i=>blockId i=k)).card=(![1,2,2,3]:Fin 4→ℕ) k:=
    (by decide : ∀ k:Fin 4,((Finset.univ:Finset (Fin 8)).filter (fun i=>blockId i=k)).card=
      (![1,2,2,3]:Fin 4→ℕ) k) k
  obtain ⟨p,coord⟩:=Cost.match_labels blockId (fun i=>e.symm (label a b i)) (fun k=>by
    have r:Finset.univ.filter (fun i=>e.symm (label a b i)=k)=
        (Finset.univ:Finset (Fin 8)).filter (fun i=>label a b i=e k):=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_eq]
    rw [r,rhs,←h]
    rfl)
  have labels (i:Fin 8):label a b (p i)=e (blockId i):=e.symm_apply_eq.mp (coord i)
  refine ⟨p,fun x=>?_⟩
  let y:=Cost.permute p x
  have w (k:Fin 4):blockBit y k=∑ i∈Finset.univ.filter (fun i:Fin 8=>blockId i=k),x (p i):=rfl
  have total:dot fullEight x=∑ k,blockBit y k:=by
    unfold dot
    simp only [fullEight,Pi.one_apply,one_mul]
    rw [←Equiv.sum_comp p x]
    exact (Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ:Finset (Fin 8))) (t:=(Finset.univ:Finset (Fin 4))) (g:=blockId) (fun _ _=>Finset.mem_univ _) (fun i:Fin 8=>x (p i))).symm
  have coords: (∑ i:Fin 8,x i • colour (label a b i))=∑ k,blockBit y k • colour (e k):=by
    rw [←Equiv.sum_comp p (fun i:Fin 8=>x i • colour (label a b i))]
    have f: (∑ i:Fin 8,x (p i) • colour (label a b (p i)))=
       ∑ i:Fin 8,x (p i) • colour (e (blockId i)):=Finset.sum_congr rfl (fun i _=>by rw [labels])
    rw [f]
    have eq:=Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ:Finset (Fin 8))) (t:=(Finset.univ:Finset (Fin 4)))
      (g:=blockId) (fun _ _=>Finset.mem_univ _) (fun i=>x (p i) • colour (e (blockId i)))
    rw [←eq]
    apply Finset.sum_congr rfl
    intro k _
    rw [w,Finset.sum_smul]
    exact Finset.sum_congr rfl (fun i hi=>by rw [(Finset.mem_filter.mp hi).2])
  have entries (j:Fin 2):
      (∑ i:Fin 8,x i • colour (label a b i)) j=if j=0 then dot a x else dot b x:=by
    rw [Finset.sum_apply]
    fin_cases j
    · simp only [if_pos rfl,dot]
      exact Finset.sum_congr rfl (fun i _=>by rw [scalar_matches]; exact mul_comm _ _)
    · rw [if_neg (by decide)]
      unfold dot
      exact Finset.sum_congr rfl (fun i _=>by rw [scalar_matches]; exact mul_comm _ _)
  have z:(∑ i:Fin 8,x i • colour (label a b i))=0↔dot a x=0∧dot b x=0:=by
    constructor
    · intro h
      exact ⟨(entries 0).symm.trans (congrFun h 0),(entries 1).symm.trans (congrFun h 1)⟩
    · rintro ⟨ha,hb⟩
      funext j
      rw [entries]
      split_ifs <;> assumption
  rw [checks,←z,total,coords]
  exact fixed_combinations e _

end Binary57.ThirteenFive
