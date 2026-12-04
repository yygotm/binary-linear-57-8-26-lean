import Binary57.FamilyEleven00ProfileData
import Binary57.FamilyEleven00Memo0
import Binary57.FamilyEleven00Part0At0
import Binary57.FamilyEleven00Part0At1
import Binary57.FamilyEleven00Part0At2
import Binary57.FamilyEleven00Part0At3
import Binary57.FamilyEleven00Part0At4
import Binary57.FamilyEleven00Part0At5
import Binary57.FamilyEleven00Part0At6
import Binary57.FamilyEleven00Part0At7
import Binary57.FamilyEleven00Memo1
import Binary57.FamilyEleven00Part1At0
import Binary57.FamilyEleven00Part1At1
import Binary57.FamilyEleven00Part1At2
import Binary57.FamilyEleven00Part1At3
import Binary57.FamilyEleven00Part1At4
import Binary57.FamilyEleven00Part1At5
import Binary57.FamilyEleven00Part1At6
import Binary57.FamilyEleven00Part1At7
namespace Binary57.LocalPrices.FamilyEleven00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck
theorem arithmetic0 :
    (survivors18.map Prod.fst).all (fun a=>
      (survivors18.map Prod.fst).all (fun b=>candidate0 a b))=true := by
  have partition : survivors18.map Prod.fst = [0, 1224] ++ [1992, 6960] ++ [7416, 8184] ++ [25392, 25848] ++ [30720, 31944] ++ [32712, 42586] ++ [47522, 50538] ++ [55954] := by decide
  nth_rw 1 [partition]
  simp only [List.all_append,profilePart0At0,profilePart0At1,profilePart0At2,profilePart0At3,profilePart0At4,profilePart0At5,profilePart0At6,profilePart0At7,Bool.true_and]
theorem reject0 (b:Fin 3→ℕ) (mem:∀ g,b g∈data.masks) (xor:b 2=b 0^^^b 1)
    (budget:∀ g,lower0 g (b g)≤data.budget (sizes0 g)):
    profileBudget data sizes0<(∑ g:Fin 3,lower0 g (b g))+highTotal index sizes0 b roots0 := by
  have a:=survive18 (b 0) (mem 0) (budget 0)
  have c:=survive18 (b 1) (mem 1) (budget 1)
  have d:=survive10 (b 2) (mem 2) (budget 2)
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
    (survivors18.map Prod.fst).all (fun a=>
      (survivors14.map Prod.fst).all (fun b=>candidate1 a b))=true := by
  have partition : survivors18.map Prod.fst = [0, 1224] ++ [1992, 6960] ++ [7416, 8184] ++ [25392, 25848] ++ [30720, 31944] ++ [32712, 42586] ++ [47522, 50538] ++ [55954] := by decide
  nth_rw 1 [partition]
  simp only [List.all_append,profilePart1At0,profilePart1At1,profilePart1At2,profilePart1At3,profilePart1At4,profilePart1At5,profilePart1At6,profilePart1At7,Bool.true_and]
theorem reject1 (b:Fin 3→ℕ) (mem:∀ g,b g∈data.masks) (xor:b 2=b 0^^^b 1)
    (budget:∀ g,lower1 g (b g)≤data.budget (sizes1 g)):
    profileBudget data sizes1<(∑ g:Fin 3,lower1 g (b g))+highTotal index sizes1 b roots1 := by
  have a:=survive18 (b 0) (mem 0) (budget 0)
  have c:=survive14 (b 1) (mem 1) (budget 1)
  have d:=survive14 (b 2) (mem 2) (budget 2)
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
    (m:D.nConst=11) (cap:∀ x:C,wt x.val≤42)
    (q:∀ x:Word 6,D.qBase (M.coord x)=data.form x) : False := by
  let N (g:Fin 3):ℕ:=(D.group (dotHom (threeDirections g))).card
  have fs:(List.ofFn N).Perm [18,18,10] ∨ (List.ofFn N).Perm [18,14,14]:=
    (D.large_frequency hk hd ev hf hi br hr empty (by omega)).2.1 m
  rcases fs with h|h
  · obtain ⟨e,sz⟩:=reorder_three_sizes N sizes0 h
    exact no_fixed_xor_profile M verified index hk hd ev hf hi br hr empty m (by omega) cap q
      e sizes0 sz (by decide) roots0 (by rw [m]; decide) lower0 covers0 bounded reject0
  · obtain ⟨e,sz⟩:=reorder_three_sizes N sizes1 h
    exact no_fixed_xor_profile M verified index hk hd ev hf hi br hr empty m (by omega) cap q
      e sizes1 sz (by decide) roots1 (by rw [m]; decide) lower1 covers1 bounded reject1

end Binary57.LocalPrices.FamilyEleven00
