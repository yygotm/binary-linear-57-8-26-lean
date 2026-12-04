import Binary57.ScalarFamilyProfile
import Binary57.ScalarFamilyGeometry
import Binary57.FamilyNine04N12
import Binary57.FamilyNine04N16
import Binary57.FamilyNine04N20
namespace Binary57.LocalPrices.FamilyNine04
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2750000

def sizesA : Fin 3→ℕ:=![20,16,12]
def sizesB : Fin 3→ℕ:=fun _=>16
def rootsA : Fin 3→Fin 3:=![0,1,2]
def rootsB : Fin 3→Fin 3:=![1,1,1]
def lowerA (g:Fin 3):ℕ→ℤ:=![lower20,lower16,lower12] g
def lowerB (_:Fin 3):ℕ→ℤ:=lower16

theorem coverA (g:Fin 3) (b:ℕ) (h:b∈data.masks) :
    ScalarClaim index (sizesA g) b (lowerA g b) := by
  fin_cases g
  · exact classify20 b h
  · exact classify16 b h
  · exact classify12 b h

theorem coverB (g:Fin 3) (b:ℕ) (h:b∈data.masks) :
    ScalarClaim index (sizesB g) b (lowerB g b) :=
  classify16 b h

theorem rejectA (b:Fin 3→ℕ) (h:∀ g,b g∈data.masks) (_:Compatible index sizesA b)
    (budget:∀ g,lowerA g (b g)≤data.budget (sizesA g)) :
    profileBudget data sizesA<(∑ g:Fin 3,lowerA g (b g))+highTotal index sizesA b rootsA := by
  have e:=survive20 (b 0) (h 0) (budget 0)
  exact (show False from List.not_mem_nil e).elim

private theorem rejectB_list :
    (survivors16.map Prod.fst).all (fun a=>(survivors16.map Prod.fst).all (fun b=>
      (survivors16.map Prod.fst).all (fun c=>
        if Compatible index sizesB ![a,b,c] then decide
          (profileBudget data sizesB < (∑ g:Fin 3,lowerB g (![a,b,c] g))+
            highTotal index sizesB ![a,b,c] rootsB)
        else true)))=true := by decide +kernel

theorem rejectB (b:Fin 3→ℕ) (h:∀ g,b g∈data.masks) (compatible:Compatible index sizesB b)
    (budget:∀ g,lowerB g (b g)≤data.budget (sizesB g)) :
    profileBudget data sizesB<(∑ g:Fin 3,lowerB g (b g))+highTotal index sizesB b rootsB := by
  have s (g:Fin 3):b g∈survivors16.map Prod.fst:=survive16 (b g) (h g) (budget g)
  have check:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp rejectB_list _ (s 0)) _ (s 1)) _ (s 2)
  have v:(![b 0,b 1,b 2]:Fin 3→ℕ)=b:=by
    funext g; fin_cases g <;> rfl
  rw [v,if_pos compatible] at check
  exact of_decide_eq_true check

variable {C:BinaryCode 57} {D:Chart C 6 2}

theorem no_model (M:MassModel D data.mass)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9) (cap:∀ x:C,wt x.val≤42) (q:∀ x:Word 6,D.qBase (M.coord x)=data.form x) :
    False := by
  let N (g:Fin 3):ℕ := (D.group (dotHom (threeDirections g))).card
  have size: (List.ofFn N).Perm [20,16,12] ∨ (List.ofFn N).Perm [16,16,16] :=
    (D.large_frequency hk hd ev hf hi br hr empty (by omega)).1 m
  have exactq (i:Fin 63):D.qBase (M.coord (point i))=data.bit i.succ:=by
    rw [q,ScalarFamily.form,show (⟨idx (point i),index_lt _⟩:Fin 64)=i.succ from Fin.ext (pointIndex i)]
  rcases size with h|h
  · obtain ⟨e,s⟩:=reorder_three_sizes N sizesA h
    exact no_fixed_profile M verified index hk hd ev hf hi br hr empty m (by omega) cap exactq
      e sizesA s (by decide) rootsA (by rw [m]; decide) lowerA coverA rejectA
  · obtain ⟨e,s⟩:=reorder_three_sizes N sizesB h
    exact no_fixed_profile M verified index hk hd ev hf hi br hr empty m (by omega) cap exactq
      e sizesB s (by decide) rootsB (by rw [m]; decide) lowerB coverB rejectB

end Binary57.LocalPrices.FamilyNine04
