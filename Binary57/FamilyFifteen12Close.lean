import Binary57.JointCanonical
import Binary57.FamilyFifteen12N14
import Binary57.JointEntry171
import Binary57.JointEntry172
import Binary57.JointEntry173
import Binary57.JointEntry174
import Binary57.JointEntry175
import Binary57.JointEntry176
import Binary57.JointEntry177
import Binary57.JointEntry178
import Binary57.JointEntry179
import Binary57.JointEntry180
import Binary57.JointEntry181
import Binary57.JointEntry182
import Binary57.JointEntry183
import Binary57.JointEntry184
import Binary57.JointEntry185
import Binary57.JointEntry186
import Binary57.JointEntry187
import Binary57.JointEntry188
import Binary57.JointEntry189
import Binary57.JointEntry190
import Binary57.JointEntry191
import Binary57.JointEntry192
import Binary57.JointEntry193
import Binary57.JointEntry194
import Binary57.JointEntry195
import Binary57.JointEntry196
import Binary57.JointEntry197
import Binary57.JointEntry198
import Binary57.JointEntry199
import Binary57.JointEntry200
import Binary57.JointEntry201
import Binary57.JointEntry202
import Binary57.JointEntry203
import Binary57.JointEntry204
import Binary57.JointEntry205
import Binary57.JointEntry206
import Binary57.JointEntry207
import Binary57.JointEntry208
import Binary57.JointEntry209
namespace Binary57.LocalPrices.FamilyFifteen12
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck

def sizes : Fin 3→ℕ := ![14,14,14]
def roots : Fin 3→Fin 3 := ![0, 0, 0]
def lower (n b:ℕ):ℤ := lower14 b
theorem bounded : ∀ b∈data.masks,b<2^16 :=by decide +kernel
theorem classify (g:Fin 3) (b:ℕ) (mem:b∈data.masks):
    ScalarClaim index (sizes g) b (lower (sizes g) b) := by
  fin_cases g
  · exact classify14 b mem
  · exact classify14 b mem
  · exact classify14 b mem

private theorem row0 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![0,41988,41988] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry177.model,by decide +kernel,Or.inl ⟨JointEntry177.certificate,JointEntry177.checked⟩⟩
  · exact ⟨JointEntry179.model,by decide +kernel,Or.inl ⟨JointEntry179.certificate,JointEntry179.checked⟩⟩
  · exact ⟨JointEntry178.model,by decide +kernel,Or.inl ⟨JointEntry178.certificate,JointEntry178.checked⟩⟩


private theorem row1 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![0,14150,14150] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry171.model,by decide +kernel,Or.inl ⟨JointEntry171.certificate,JointEntry171.checked⟩⟩
  · exact ⟨JointEntry173.model,by decide +kernel,Or.inl ⟨JointEntry173.certificate,JointEntry173.checked⟩⟩
  · exact ⟨JointEntry172.model,by decide +kernel,Or.inl ⟨JointEntry172.certificate,JointEntry172.checked⟩⟩


private theorem row2 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![0,21454,21454] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry174.model,by decide +kernel,Or.inl ⟨JointEntry174.certificate,JointEntry174.checked⟩⟩
  · exact ⟨JointEntry176.model,by decide +kernel,Or.inl ⟨JointEntry176.certificate,JointEntry176.checked⟩⟩
  · exact ⟨JointEntry175.model,by decide +kernel,Or.inl ⟨JointEntry175.certificate,JointEntry175.checked⟩⟩


private theorem row3 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![14150,20492,26442] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry183.model,by decide +kernel,Or.inl ⟨JointEntry183.certificate,JointEntry183.checked⟩⟩
  · exact ⟨JointEntry185.model,by decide +kernel,Or.inl ⟨JointEntry185.certificate,JointEntry185.checked⟩⟩
  · exact ⟨JointEntry184.model,by decide +kernel,Or.inl ⟨JointEntry184.certificate,JointEntry184.checked⟩⟩


private theorem row4 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![14150,49998,62472] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry189.model,by decide +kernel,Or.inl ⟨JointEntry189.certificate,JointEntry189.checked⟩⟩
  · exact ⟨JointEntry191.model,by decide +kernel,Or.inl ⟨JointEntry191.certificate,JointEntry191.checked⟩⟩
  · exact ⟨JointEntry190.model,by decide +kernel,Or.inl ⟨JointEntry190.certificate,JointEntry190.checked⟩⟩


private theorem row5 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![14150,36992,42950] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry186.model,by decide +kernel,Or.inl ⟨JointEntry186.certificate,JointEntry186.checked⟩⟩
  · exact ⟨JointEntry188.model,by decide +kernel,Or.inl ⟨JointEntry188.certificate,JointEntry188.checked⟩⟩
  · exact ⟨JointEntry187.model,by decide +kernel,Or.inl ⟨JointEntry187.certificate,JointEntry187.checked⟩⟩


private theorem row6 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![26442,41988,49998] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry198.model,by decide +kernel,Or.inl ⟨JointEntry198.certificate,JointEntry198.checked⟩⟩
  · exact ⟨JointEntry200.model,by decide +kernel,Or.inl ⟨JointEntry200.certificate,JointEntry200.checked⟩⟩
  · exact ⟨JointEntry199.model,by decide +kernel,Or.inl ⟨JointEntry199.certificate,JointEntry199.checked⟩⟩


private theorem row7 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![20492,41988,62472] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry192.model,by decide +kernel,Or.inl ⟨JointEntry192.certificate,JointEntry192.checked⟩⟩
  · exact ⟨JointEntry194.model,by decide +kernel,Or.inl ⟨JointEntry194.certificate,JointEntry194.checked⟩⟩
  · exact ⟨JointEntry193.model,by decide +kernel,Or.inl ⟨JointEntry193.certificate,JointEntry193.checked⟩⟩


private theorem row8 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![962,41988,42950] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry207.model,by decide +kernel,Or.inl ⟨JointEntry207.certificate,JointEntry207.checked⟩⟩
  · exact ⟨JointEntry209.model,by decide +kernel,Or.inl ⟨JointEntry209.certificate,JointEntry209.checked⟩⟩
  · exact ⟨JointEntry208.model,by decide +kernel,Or.inl ⟨JointEntry208.certificate,JointEntry208.checked⟩⟩


private theorem row9 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![962,20492,21454] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry204.model,by decide +kernel,Or.inl ⟨JointEntry204.certificate,JointEntry204.checked⟩⟩
  · exact ⟨JointEntry206.model,by decide +kernel,Or.inl ⟨JointEntry206.certificate,JointEntry206.checked⟩⟩
  · exact ⟨JointEntry205.model,by decide +kernel,Or.inl ⟨JointEntry205.certificate,JointEntry205.checked⟩⟩


private theorem row10 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![962,13444,14150] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry201.model,by decide +kernel,Or.inl ⟨JointEntry201.certificate,JointEntry201.checked⟩⟩
  · exact ⟨JointEntry203.model,by decide +kernel,Or.inl ⟨JointEntry203.certificate,JointEntry203.checked⟩⟩
  · exact ⟨JointEntry202.model,by decide +kernel,Or.inl ⟨JointEntry202.certificate,JointEntry202.checked⟩⟩


private theorem row11 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![13444,21454,26442] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry180.model,by decide +kernel,Or.inl ⟨JointEntry180.certificate,JointEntry180.checked⟩⟩
  · exact ⟨JointEntry182.model,by decide +kernel,Or.inl ⟨JointEntry182.certificate,JointEntry182.checked⟩⟩
  · exact ⟨JointEntry181.model,by decide +kernel,Or.inl ⟨JointEntry181.certificate,JointEntry181.checked⟩⟩


private theorem row12 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![21454,42950,62472] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 1) ∨ e=(some 11):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry195.model,by decide +kernel,Or.inl ⟨JointEntry195.certificate,JointEntry195.checked⟩⟩
  · exact ⟨JointEntry197.model,by decide +kernel,Or.inl ⟨JointEntry197.certificate,JointEntry197.checked⟩⟩
  · exact ⟨JointEntry196.model,by decide +kernel,Or.inl ⟨JointEntry196.certificate,JointEntry196.checked⟩⟩

def residual : List (ℕ×ℕ):=[(0,41988), (0,14150), (0,21454), (14150,20492), (14150,49998), (14150,36992), (26442,41988), (20492,41988), (962,41988), (962,20492), (962,13444), (13444,21454), (21454,42950)]
def whole (a b:ℕ):Bool :=
  if a≤b ∧ (b≤a^^^b) ∧ a^^^b∈survivors14.map Prod.fst then
    decide (profileBudget data sizes < (∑ g:Fin 3,lower (sizes g) (![a,b,a^^^b] g))+
      highTotal index sizes ![a,b,a^^^b] roots ∨ (a,b)∈residual)
  else true

theorem arithmetic : (survivors14.map Prod.fst).all (fun a=>
    (survivors14.map Prod.fst).all (fun b=>whole a b))=true :=by decide +kernel

theorem resolve_pair (a b:ℕ) (ha:(a,b)∈residual) (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![a,b,a^^^b] e J ∧ JointOutcome J :=by
  have split:∀ a b:ℕ,(a,b)∈residual→(a,b)=(0,41988) ∨ (a,b)=(0,14150) ∨ (a,b)=(0,21454) ∨ (a,b)=(14150,20492) ∨ (a,b)=(14150,49998) ∨ (a,b)=(14150,36992) ∨ (a,b)=(26442,41988) ∨ (a,b)=(20492,41988) ∨ (a,b)=(962,41988) ∨ (a,b)=(962,20492) ∨ (a,b)=(962,13444) ∨ (a,b)=(13444,21454) ∨ (a,b)=(21454,42950):=by
    intro a b r
    simpa only [residual,List.mem_cons,List.not_mem_nil,or_false] using r
  rcases split a b ha with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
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
  · cases hh
    exact row11 e he
  · cases hh
    exact row12 e he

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

end Binary57.LocalPrices.FamilyFifteen12
