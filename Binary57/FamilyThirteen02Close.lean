import Binary57.JointCanonical
import Binary57.FamilyThirteen02N12
import Binary57.FamilyThirteen02N16
import Binary57.JointEntry012
import Binary57.JointEntry013
import Binary57.JointEntry014
import Binary57.JointEntry015
import Binary57.JointEntry016
import Binary57.JointEntry017
import Binary57.JointEntry018
import Binary57.JointEntry019
import Binary57.JointEntry020
import Binary57.JointEntry021
import Binary57.JointEntry022
import Binary57.JointEntry023
import Binary57.JointEntry024
import Binary57.JointEntry025
import Binary57.JointEntry026
import Binary57.JointEntry027
import Binary57.JointEntry028
import Binary57.JointEntry029
import Binary57.JointEntry030
import Binary57.JointEntry031
import Binary57.JointEntry032
import Binary57.JointEntry033
import Binary57.JointEntry034
import Binary57.JointEntry035
import Binary57.JointEntry036
import Binary57.JointEntry037
import Binary57.JointEntry038
import Binary57.JointEntry039
import Binary57.JointEntry040
import Binary57.JointEntry041
import Binary57.JointEntry042
import Binary57.JointEntry043
import Binary57.JointEntry044
namespace Binary57.LocalPrices.FamilyThirteen02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck

def sizes : Fin 3→ℕ := ![16,16,12]
def roots : Fin 3→Fin 3 := ![0, 0, 1]
def lower (n b:ℕ):ℤ := if n=16 then lower16 b else lower12 b
theorem bounded : ∀ b∈data.masks,b<2^16 :=by decide +kernel
theorem classify (g:Fin 3) (b:ℕ) (mem:b∈data.masks):
    ScalarClaim index (sizes g) b (lower (sizes g) b) := by
  fin_cases g
  · exact classify16 b mem
  · exact classify16 b mem
  · exact classify12 b mem

private theorem row0 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![52679,52679,0] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry036.model,by decide +kernel,Or.inl ⟨JointEntry036.certificate,JointEntry036.checked⟩⟩
  · exact ⟨JointEntry037.model,by decide +kernel,Or.inl ⟨JointEntry037.certificate,JointEntry037.checked⟩⟩
  · exact ⟨JointEntry038.model,by decide +kernel,Or.inl ⟨JointEntry038.certificate,JointEntry038.checked⟩⟩


private theorem row1 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![8271,8271,0] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry042.model,by decide +kernel,Or.inl ⟨JointEntry042.certificate,JointEntry042.checked⟩⟩
  · exact ⟨JointEntry043.model,by decide +kernel,Or.inl ⟨JointEntry043.certificate,JointEntry043.checked⟩⟩
  · exact ⟨JointEntry044.model,by decide +kernel,Or.inl ⟨JointEntry044.certificate,JointEntry044.checked⟩⟩


private theorem row2 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![60503,60503,0] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry039.model,by decide +kernel,Or.inl ⟨JointEntry039.certificate,JointEntry039.checked⟩⟩
  · exact ⟨JointEntry040.model,by decide +kernel,Or.inl ⟨JointEntry040.certificate,JointEntry040.checked⟩⟩
  · exact ⟨JointEntry041.model,by decide +kernel,Or.inl ⟨JointEntry041.certificate,JointEntry041.checked⟩⟩


private theorem row3 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![479,4133,4602] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry012.model,by decide +kernel,Or.inl ⟨JointEntry012.certificate,JointEntry012.checked⟩⟩
  · exact ⟨JointEntry013.model,by decide +kernel,Or.inl ⟨JointEntry013.certificate,JointEntry013.checked⟩⟩
  · exact ⟨JointEntry014.model,by decide +kernel,Or.inl ⟨JointEntry014.certificate,JointEntry014.checked⟩⟩


private theorem row4 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![479,6967,6888] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry030.model,by decide +kernel,Or.inl ⟨JointEntry030.certificate,JointEntry030.checked⟩⟩
  · exact ⟨JointEntry031.model,by decide +kernel,Or.inl ⟨JointEntry031.certificate,JointEntry031.checked⟩⟩
  · exact ⟨JointEntry032.model,by decide +kernel,Or.inl ⟨JointEntry032.certificate,JointEntry032.checked⟩⟩


private theorem row5 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![479,56381,56802] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry021.model,by decide +kernel,Or.inl ⟨JointEntry021.certificate,JointEntry021.checked⟩⟩
  · exact ⟨JointEntry022.model,by decide +kernel,Or.inl ⟨JointEntry022.certificate,JointEntry022.checked⟩⟩
  · exact ⟨JointEntry023.model,by decide +kernel,Or.inl ⟨JointEntry023.certificate,JointEntry023.checked⟩⟩


private theorem row6 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![479,63167,63328] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry027.model,by decide +kernel,Or.inl ⟨JointEntry027.certificate,JointEntry027.checked⟩⟩
  · exact ⟨JointEntry028.model,by decide +kernel,Or.inl ⟨JointEntry028.certificate,JointEntry028.checked⟩⟩
  · exact ⟨JointEntry029.model,by decide +kernel,Or.inl ⟨JointEntry029.certificate,JointEntry029.checked⟩⟩


private theorem row7 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![479,52679,52248] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry018.model,by decide +kernel,Or.inl ⟨JointEntry018.certificate,JointEntry018.checked⟩⟩
  · exact ⟨JointEntry019.model,by decide +kernel,Or.inl ⟨JointEntry019.certificate,JointEntry019.checked⟩⟩
  · exact ⟨JointEntry020.model,by decide +kernel,Or.inl ⟨JointEntry020.certificate,JointEntry020.checked⟩⟩


private theorem row8 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![479,8271,8592] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry033.model,by decide +kernel,Or.inl ⟨JointEntry033.certificate,JointEntry033.checked⟩⟩
  · exact ⟨JointEntry034.model,by decide +kernel,Or.inl ⟨JointEntry034.certificate,JointEntry034.checked⟩⟩
  · exact ⟨JointEntry035.model,by decide +kernel,Or.inl ⟨JointEntry035.certificate,JointEntry035.checked⟩⟩


private theorem row9 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![479,60503,60808] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry024.model,by decide +kernel,Or.inl ⟨JointEntry024.certificate,JointEntry024.checked⟩⟩
  · exact ⟨JointEntry025.model,by decide +kernel,Or.inl ⟨JointEntry025.certificate,JointEntry025.checked⟩⟩
  · exact ⟨JointEntry026.model,by decide +kernel,Or.inl ⟨JointEntry026.certificate,JointEntry026.checked⟩⟩


private theorem row10 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![479,479,0] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 21) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry015.model,by decide +kernel,Or.inl ⟨JointEntry015.certificate,JointEntry015.checked⟩⟩
  · exact ⟨JointEntry016.model,by decide +kernel,Or.inl ⟨JointEntry016.certificate,JointEntry016.checked⟩⟩
  · exact ⟨JointEntry017.model,by decide +kernel,Or.inl ⟨JointEntry017.certificate,JointEntry017.checked⟩⟩

def residual : List (ℕ×ℕ):=[(52679,52679), (8271,8271), (60503,60503), (479,4133), (479,6967), (479,56381), (479,63167), (479,52679), (479,8271), (479,60503), (479,479)]
def whole (a b:ℕ):Bool :=
  if a≤b ∧ True ∧ a^^^b∈survivors12.map Prod.fst then
    decide (profileBudget data sizes < (∑ g:Fin 3,lower (sizes g) (![a,b,a^^^b] g))+
      highTotal index sizes ![a,b,a^^^b] roots ∨ (a,b)∈residual)
  else true

theorem arithmetic : (survivors16.map Prod.fst).all (fun a=>
    (survivors16.map Prod.fst).all (fun b=>whole a b))=true :=by decide +kernel

theorem resolve_pair (a b:ℕ) (ha:(a,b)∈residual) (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![a,b,a^^^b] e J ∧ JointOutcome J :=by
  have split:∀ a b:ℕ,(a,b)∈residual→(a,b)=(52679,52679) ∨ (a,b)=(8271,8271) ∨ (a,b)=(60503,60503) ∨ (a,b)=(479,4133) ∨ (a,b)=(479,6967) ∨ (a,b)=(479,56381) ∨ (a,b)=(479,63167) ∨ (a,b)=(479,52679) ∨ (a,b)=(479,8271) ∨ (a,b)=(479,60503) ∨ (a,b)=(479,479):=by
    intro a b r
    simpa only [residual,List.mem_cons,List.not_mem_nil,or_false] using r
  rcases split a b ha with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · cases hh
    exact row0 e he
  · cases hh
    exact row1 e he
  · cases hh
    exact row2 e he
  · cases hh
    exact row3 e he
  · cases hh
    exact row4 e he
  · cases hh
    exact row5 e he
  · cases hh
    exact row6 e he
  · cases hh
    exact row7 e he
  · cases hh
    exact row8 e he
  · cases hh
    exact row9 e he
  · cases hh
    exact row10 e he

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

end Binary57.LocalPrices.FamilyThirteen02
