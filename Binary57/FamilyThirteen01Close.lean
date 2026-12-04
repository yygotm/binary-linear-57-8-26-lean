import Binary57.FamilyThirteen01JointData
import Binary57.FamilyThirteen01JointMemo
import Binary57.FamilyThirteen01JointPart00
import Binary57.FamilyThirteen01JointPart01
import Binary57.FamilyThirteen01JointPart02
import Binary57.FamilyThirteen01JointPart03
import Binary57.FamilyThirteen01JointPart04
import Binary57.FamilyThirteen01JointPart05
import Binary57.FamilyThirteen01JointPart06
import Binary57.FamilyThirteen01JointPart07
namespace Binary57.LocalPrices.FamilyThirteen01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck
theorem arithmetic : (survivors16.map Prod.fst).all (fun a=>
    (survivors16.map Prod.fst).all (fun b=>whole a b))=true:=by
  have f : wholeFast=whole:=by funext a b; exact whole_fast a b
  rw [←f]
  have partition : survivors16.map Prod.fst = [1231, 1999, 7375] ++ [8143, 9375, 10143] ++ [15519, 16287, 17583] ++ [18351, 23727, 24495] ++ [25855, 26623, 31999] ++ [32767, 36239, 36495] ++ [38287, 38543, 60863] ++ [61119, 62911, 63167] := by decide
  nth_rw 1 [partition]
  simp only [List.all_append,fastPart0,fastPart1,fastPart2,fastPart3,fastPart4,fastPart5,fastPart6,fastPart7,Bool.true_and]
theorem resolve_pair (a b:ℕ) (ha:(a,b)∈residual) (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![a,b,a^^^b] e J ∧ JointOutcome J :=by
  simp [residual] at ha

theorem table (b:Fin 3→ℕ) (mem:∀ g,b g∈data.masks) (xor:b 2=b 0^^^b 1) (ord:b 0≤b 1)
    (ord2:sizes 1=sizes 2→b 1≤b 2)
    (bud:∀ g,lower (sizes g) (b g)≤data.budget (sizes g))
    (top:(∑ g:Fin 3,lower (sizes g) (b g))+highTotal index sizes b roots≤profileBudget data sizes)
    (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes b e J ∧ JointOutcome J := by
  have a:=survive16 (b 0) (mem 0) (bud 0)
  have c:=survive16 (b 1) (mem 1) (bud 1)
  have d:=survive12 (b 2) (mem 2) (bud 2)
  rw [xor] at d
  have good:=List.all_eq_true.mp (List.all_eq_true.mp arithmetic _ a) _ c
  have order:True:=by
    trivial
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
    (m:D.nConst=13) (cap:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (q:∀ x:Word 6,D.qBase (M.coord x)=data.form x) : False :=by
  let N (g:Fin 3):ℕ:=(D.group (dotHom (threeDirections g))).card
  have fs:(List.ofFn N).Perm [16,16,12]:=
    (D.large_frequency hk hd ev hf hi br hr empty (by omega)).2.2.1 m
  obtain ⟨e,sz⟩:=reorder_three_sizes N sizes fs
  exact no_fixed_joint_profile M verified index hk hd ev hf hi br hr empty (by rw [m]; decide)
    (by omega) cap b11 q e sizes (Or.inl rfl) sz (by decide) roots
    (by rw [m]; decide) lower classify bounded table

end Binary57.LocalPrices.FamilyThirteen01
