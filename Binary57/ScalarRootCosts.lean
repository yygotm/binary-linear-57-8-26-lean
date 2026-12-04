import Binary57.EvenAuxPrice
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Marks Chart JointCheck EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def rootLower (roots:Fin 3→Fin 3) (a b c:ℕ):ℕ :=
  let x:ℕ := (roots 0).val
  let y:ℕ := (roots 1).val
  let z:ℕ := (roots 2).val
  min (x*a+y*b+z*c) (min (x*a+z*b+y*c) (min (y*a+x*b+z*c)
    (min (y*a+z*b+x*c) (min (z*a+x*b+y*c) (z*a+y*b+x*c)))))

private theorem root_orders : ∀ r s:Fin 3→Fin 3,
    (List.ofFn r).Perm (List.ofFn s) →
    (r 0=s 0 ∧ r 1=s 1 ∧ r 2=s 2) ∨ (r 0=s 0 ∧ r 1=s 2 ∧ r 2=s 1) ∨
    (r 0=s 1 ∧ r 1=s 0 ∧ r 2=s 2) ∨ (r 0=s 1 ∧ r 1=s 2 ∧ r 2=s 0) ∨
    (r 0=s 2 ∧ r 1=s 0 ∧ r 2=s 1) ∨ (r 0=s 2 ∧ r 1=s 1 ∧ r 2=s 0) := by decide +kernel

theorem rootLower_le (r s:Fin 3→Fin 3) (perm:(List.ofFn r).Perm (List.ofFn s)) (a b c:ℕ) :
    rootLower s a b c≤(r 0).val*a+(r 1).val*b+(r 2).val*c := by
  unfold rootLower
  rcases root_orders r s perm with h|h|h|h|h|h
  all_goals
    rw [h.1,h.2.1,h.2.2]
    first
    | exact min_le_left _ _
    | exact (min_le_right _ _).trans (min_le_left _ _)
    | exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    | exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    | exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    | exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

def quadHeight (t:Quad) (i:Fin 4):ℕ:=t.parts[i.val]!

def rootOK (v q:ℕ) (roots:Fin 3→Fin 3) (t:Quad) (k:Fin 4):Prop :=
  (rootLower roots (quadHeight t (k.succAbove 0)) (quadHeight t (k.succAbove 1))
    (quadHeight t (k.succAbove 2)):ℤ)≤22+4*(q:ℤ)+2*v-9*(quadHeight t k:ℤ)

instance (v q:ℕ) (roots:Fin 3→Fin 3) (t:Quad) (k:Fin 4):Decidable (rootOK v q roots t k) := by
  unfold rootOK; infer_instance

def cutsOK (m v q odd:ℕ) (roots:Fin 3→Fin 3) (t:Quad):Bool :=
  decide (t.sum=v ∧ (q=0→t.last≤3) ∧ (q=1 ∧ v+(m-1)/2≥9→t.first=0) ∧
    (v%2=0→(List.ofFn fun i:Fin 3=>matchParity t i).count 1=odd) ∧
    ∀ k:Fin 4,rootOK v q roots t k)

def cutLower (m v q odd:ℕ) (roots:Fin 3→Fin 3):ℕ :=
  (cuts.filter (cutsOK m v q odd roots)).foldl (fun best t=>min best (joint v t)) 1000

theorem cutLower_le (m v q odd:ℕ) (roots:Fin 3→Fin 3) (t:Quad)
    (mt:t∈cuts) (ok:cutsOK m v q odd roots t=true) :
    cutLower m v q odd roots≤joint v t :=
  fold_min_le _ _ _ _ (List.mem_filter.mpr ⟨mt,ok⟩)

theorem sorted_height (H:Word 2→Fin 5) (e:Fin 4≃Word 2) (j:Fin 4) :
    quadHeight (sortedQuad H e) j=(H (e j)).val := by
  fin_cases j <;> rfl

variable {C:BinaryCode 57} (D:Chart C 6 2)

 


theorem actual_root_cost (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (z:Word 6) (nz:z≠0) (H:Word 2→Fin 5) (hH:∀ u,(H u).val=D.ht z u)
    (e:Fin 4≃Word 2) (roots rel:Fin 3→Fin 3)
    (known:∀ g:Fin 3,(rel g).val=D.ht 0 (threeDirections g))
    (per:(List.ofFn rel).Perm (List.ofFn roots)) (k:Fin 4) (j:Fin 57)
    (on:(D.word z (e k)).val j≠0) :
    (rootLower roots ((H (e (k.succAbove 0))).val) ((H (e (k.succAbove 1))).val)
      ((H (e (k.succAbove 2))).val):ℤ) ≤ products (D.word z (e k)) j := by
  have ne (i:Fin 3):e k+e (k.succAbove i)≠0:=by
    intro eq
    have f:=e.injective ((add_eq_zero_iff_eq _ _).mp eq)
    exact Fin.succAbove_ne _ _ f.symm
  have choose (u:Word 2) (n:u≠0):∃ g:Fin 3,threeDirections g=u:=
    (by decide : ∀ u:Word 2,u≠0→∃ g:Fin 3,threeDirections g=u) u n
  choose f hf using fun i=>choose _ (ne i)
  have finj:Function.Injective f:=by
    intro i j eq
    apply Fin.succAbove_right_injective
    apply e.injective
    apply add_left_cancel (a:=e k)
    rw [←hf i,←hf j,eq]
  let E:Equiv.Perm (Fin 3):=Equiv.ofBijective f ⟨finj,Finite.surjective_of_injective finj⟩
  let rootNow (i:Fin 3):Fin 3:=rel (E i)
  have p:(List.ofFn rootNow).Perm (List.ofFn roots):=(E.ofFn_comp_perm rel).trans per
  have a:=rootLower_le rootNow roots p (H (e (k.succAbove 0))).val
    (H (e (k.succAbove 1))).val (H (e (k.succAbove 2))).val
  have sum:(∑ g:Fin 3,D.ht 0 (threeDirections g)*D.ht z (e k+threeDirections g))=
      ∑ i:Fin 3,(((rootNow i).val:ℤ)*((H (e (k.succAbove i))).val:ℤ)) := by
    rw [←Equiv.sum_comp E (fun g:Fin 3=>D.ht 0 (threeDirections g)*D.ht z (e k+threeDirections g))]
    apply Finset.sum_congr rfl
    intro i _
    rw [show threeDirections (E i)=e k+e (k.succAbove i) from hf i]
    have c:e k+(e k+e (k.succAbove i))=e (k.succAbove i):=by
      funext i
      exact (by decide : ∀ a b:F,a+(a+b)=b) _ _
    rw [c,hH,show (rootNow i).val=D.ht 0 (threeDirections (E i)) from known _,
      show threeDirections (E i)=e k+e (k.succAbove i) from hf i]
  have d:=D.root_pairs_le hd ev z nz (e k) j on
  have eq:(∑ r∈Finset.univ.erase (0:Word 2),D.ht 0 r*D.ht z (e k+r))=
      ∑ g:Fin 3,D.ht 0 (threeDirections g)*D.ht z (e k+threeDirections g) := by
    let U:Fin 3↪Word 2:=⟨threeDirections,(by decide : Function.Injective threeDirections)⟩
    have set:Finset.univ.map U=Finset.univ.erase (0:Word 2):=by decide
    rw [←set,Finset.sum_map]
    rfl
  rw [eq,sum,Fin.sum_univ_three] at d
  exact le_trans (by exact_mod_cast a) d

end Binary57.LocalPrices
