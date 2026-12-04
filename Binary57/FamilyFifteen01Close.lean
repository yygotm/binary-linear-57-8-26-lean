import Binary57.FamilyFifteen01JointData
import Binary57.FamilyFifteen01JointMemo
import Binary57.FamilyFifteen01JointPart00
import Binary57.FamilyFifteen01JointPart01
import Binary57.FamilyFifteen01JointPart02
import Binary57.FamilyFifteen01JointPart03
import Binary57.FamilyFifteen01JointPart04
import Binary57.FamilyFifteen01JointPart05
import Binary57.FamilyFifteen01JointPart06
import Binary57.FamilyFifteen01JointPart07
import Binary57.FamilyFifteen01JointPart08
import Binary57.FamilyFifteen01JointPart09
import Binary57.FamilyFifteen01JointPart10
import Binary57.FamilyFifteen01JointPart11
import Binary57.FamilyFifteen01JointPart12
import Binary57.FamilyFifteen01JointPart13
import Binary57.FamilyFifteen01JointPart14
import Binary57.FamilyFifteen01JointPart15
import Binary57.FamilyFifteen01JointPart16
import Binary57.FamilyFifteen01JointPart17
namespace Binary57.LocalPrices.FamilyFifteen01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck
theorem arithmetic : (survivors14.map Prod.fst).all (fun a=>
    (survivors14.map Prod.fst).all (fun b=>whole a b))=true:=by
  have f : wholeFast=whole:=by funext a b; exact whole_fast a b
  rw [←f]
  have partition : survivors14.map Prod.fst = [448, 1480, 2064] ++ [2512, 3096, 3544] ++ [4128, 4576, 5160] ++ [5608, 6192, 6640] ++ [7224, 7672, 8668] ++ [9684, 10252, 10700] ++ [11268, 11716, 12348] ++ [12796, 13364, 13812] ++ [14380, 14828, 15396] ++ [15844, 50112, 50696] ++ [51144, 51728, 52176] ++ [52760, 54824, 55272] ++ [55856, 56304, 56888] ++ [57336, 58332, 58900] ++ [59348, 59916, 60364] ++ [60932, 63028, 63476] ++ [64044, 64492, 65060] ++ [65508] := by decide
  nth_rw 1 [partition]
  simp only [List.all_append,fastPart0,fastPart1,fastPart2,fastPart3,fastPart4,fastPart5,fastPart6,fastPart7,fastPart8,fastPart9,fastPart10,fastPart11,fastPart12,fastPart13,fastPart14,fastPart15,fastPart16,fastPart17,Bool.true_and]
theorem resolve_pair (a b:ℕ) (ha:(a,b)∈residual) (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![a,b,a^^^b] e J ∧ JointOutcome J :=by
  simp [residual] at ha

theorem table (b:Fin 3→ℕ) (mem:∀ g,b g∈data.masks) (xor:b 2=b 0^^^b 1) (ord:b 0≤b 1)
    (ord2:sizes 1=sizes 2→b 1≤b 2)
    (bud:∀ g,lower (sizes g) (b g)≤data.budget (sizes g))
    (top:(∑ g:Fin 3,lower (sizes g) (b g))+highTotal index sizes b roots≤profileBudget data sizes)
    (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes b e J ∧ JointOutcome J := by
  have a:=survive14 (b 0) (mem 0) (bud 0)
  have c:=survive14 (b 1) (mem 1) (bud 1)
  have d:=survive14 (b 2) (mem 2) (bud 2)
  rw [xor] at d
  have good:=List.all_eq_true.mp (List.all_eq_true.mp arithmetic _ a) _ c
  have order:b 1≤b 0^^^b 1:=by
    rw [←xor]; exact ord2 rfl
  rw [whole,if_pos ⟨ord,order,d⟩] at good
  have eq:(![b 0,b 1,b 0^^^b 1]:Fin 3→ℕ)=b:=by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact xor.symm
  have fits: (b 0,b 1)∈residual:= (of_decide_eq_true good).resolve_left (by rw [eq]; exact not_lt.mpr top)
  rw [←eq]
  exact resolve_pair _ _ fits e he

variable {C:BinaryCode 57} {D:Chart C 6 2}
theorem no_model (M:MassModel D data.mass)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=15) (cap:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (q:∀ x:Word 6,D.qBase (M.coord x)=data.form x) : False :=by
  let N (g:Fin 3):ℕ:=(D.group (dotHom (threeDirections g))).card
  have fs:(List.ofFn N).Perm [14,14,14]:=
    (D.large_frequency hk hd ev hf hi br hr empty (by omega)).2.2.2 m
  obtain ⟨e,sz⟩:=reorder_three_sizes N sizes fs
  exact no_fixed_joint_profile M verified index hk hd ev hf hi br hr empty (by rw [m]; decide)
    (by omega) cap b11 q e sizes (Or.inr (by funext g; fin_cases g <;> rfl)) sz (by decide) roots
    (by rw [m]; decide) lower classify bounded table

end Binary57.LocalPrices.FamilyFifteen01
