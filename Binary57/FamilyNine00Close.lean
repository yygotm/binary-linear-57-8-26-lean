import Binary57.FamilyNine00ProfileData
import Binary57.FamilyNine00Memo0
import Binary57.FamilyNine00Memo1
import Binary57.FamilyNine00Part1At0
import Binary57.FamilyNine00Part1At1
import Binary57.FamilyNine00Part1At2
import Binary57.FamilyNine00Part1At3
import Binary57.FamilyNine00Part1At4
import Binary57.FamilyNine00Part1At5
import Binary57.FamilyNine00Part1At6
import Binary57.FamilyNine00Part1At7
namespace Binary57.LocalPrices.FamilyNine00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck
theorem arithmetic0 :
    (survivors20.map Prod.fst).all (fun a=>
      (survivors16.map Prod.fst).all (fun b=>candidate0 a b))=true := by decide +kernel
theorem reject0 (b:Fin 3→ℕ) (mem:∀ g,b g∈data.masks) (xor:b 2=b 0^^^b 1)
    (budget:∀ g,lower0 g (b g)≤data.budget (sizes0 g)):
    profileBudget data sizes0<(∑ g:Fin 3,lower0 g (b g))+highTotal index sizes0 b roots0 := by
  have a:=survive20 (b 0) (mem 0) (budget 0)
  have c:=survive16 (b 1) (mem 1) (budget 1)
  have d:=survive12 (b 2) (mem 2) (budget 2)
  have fit:=List.all_eq_true.mp (List.all_eq_true.mp arithmetic0 _ a) _ c
  rw [xor] at d
  unfold candidate0 at fit
  rw [if_pos d] at fit
  have vector:(![b 0,b 1,b 0^^^b 1]:Fin 3→ℕ)=b:=by
    funext i; fin_cases i
    · rfl
    · rfl
    · exact xor.symm
  rw [vector] at fit
  rw [cached_high_eq _ _ _ roots0 memo0 memo0_checked] at fit
  exact of_decide_eq_true fit

theorem arithmetic1 :
    (survivors16.map Prod.fst).all (fun a=>
      (survivors16.map Prod.fst).all (fun b=>candidate1 a b))=true := by
  have partition : survivors16.map Prod.fst = [0, 408] ++ [1158, 2310] ++ [3096, 3456] ++ [4614, 5760] ++ [6912, 8070] ++ [49176, 49536] ++ [52224, 52632] ++ [53790] := by decide
  nth_rw 1 [partition]
  simp only [List.all_append,profilePart1At0,profilePart1At1,profilePart1At2,profilePart1At3,profilePart1At4,profilePart1At5,profilePart1At6,profilePart1At7,Bool.true_and]
theorem reject1 (b:Fin 3→ℕ) (mem:∀ g,b g∈data.masks) (xor:b 2=b 0^^^b 1)
    (budget:∀ g,lower1 g (b g)≤data.budget (sizes1 g)):
    profileBudget data sizes1<(∑ g:Fin 3,lower1 g (b g))+highTotal index sizes1 b roots1 := by
  have a:=survive16 (b 0) (mem 0) (budget 0)
  have c:=survive16 (b 1) (mem 1) (budget 1)
  have d:=survive16 (b 2) (mem 2) (budget 2)
  have fit:=List.all_eq_true.mp (List.all_eq_true.mp arithmetic1 _ a) _ c
  rw [xor] at d
  unfold candidate1 at fit
  rw [if_pos d] at fit
  have vector:(![b 0,b 1,b 0^^^b 1]:Fin 3→ℕ)=b:=by
    funext i; fin_cases i
    · rfl
    · rfl
    · exact xor.symm
  rw [vector] at fit
  rw [cached_high_eq _ _ _ roots1 memo1 memo1_checked] at fit
  exact of_decide_eq_true fit

variable {C:BinaryCode 57} {D:Chart C 6 2}
theorem no_model (M:MassModel D data.mass)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9) (cap:∀ x:C,wt x.val≤42)
    (q:∀ x:Word 6,D.qBase (M.coord x)=data.form x) : False := by
  let N (g:Fin 3):ℕ:=(D.group (dotHom (threeDirections g))).card
  have fs:(List.ofFn N).Perm [20,16,12] ∨ (List.ofFn N).Perm [16,16,16]:=
    (D.large_frequency hk hd ev hf hi br hr empty (by omega)).1 m
  rcases fs with h|h
  · obtain ⟨e,sz⟩:=reorder_three_sizes N sizes0 h
    exact no_fixed_xor_profile M verified index hk hd ev hf hi br hr empty m (by omega) cap q
      e sizes0 sz (by decide) roots0 (by rw [m]; decide) lower0 covers0 bounded reject0
  · obtain ⟨e,sz⟩:=reorder_three_sizes N sizes1 h
    exact no_fixed_xor_profile M verified index hk hd ev hf hi br hr empty m (by omega) cap q
      e sizes1 sz (by decide) roots1 (by rw [m]; decide) lower1 covers1 bounded reject1

end Binary57.LocalPrices.FamilyNine00
