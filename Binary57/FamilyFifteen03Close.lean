import Binary57.FamilyFifteen03JointData
import Binary57.FamilyFifteen03JointMemo
import Binary57.FamilyFifteen03JointPart00
import Binary57.FamilyFifteen03JointPart01
import Binary57.FamilyFifteen03JointPart02
import Binary57.FamilyFifteen03JointPart03
import Binary57.FamilyFifteen03JointPart04
import Binary57.FamilyFifteen03JointPart05
import Binary57.FamilyFifteen03JointPart06
import Binary57.FamilyFifteen03JointPart07
import Binary57.FamilyFifteen03JointPart08
import Binary57.FamilyFifteen03JointPart09
import Binary57.FamilyFifteen03JointPart10
import Binary57.FamilyFifteen03JointPart11
import Binary57.FamilyFifteen03JointPart12
import Binary57.FamilyFifteen03JointPart13
import Binary57.FamilyFifteen03JointPart14
import Binary57.FamilyFifteen03JointPart15
import Binary57.FamilyFifteen03JointPart16
import Binary57.FamilyFifteen03JointPart17
import Binary57.JointEntry129
import Binary57.JointEntry130
import Binary57.JointEntry131
import Binary57.JointEntry132
import Binary57.JointEntry133
import Binary57.JointEntry134
import Binary57.JointEntry135
import Binary57.JointEntry136
import Binary57.JointEntry137
import Binary57.JointEntry138
import Binary57.JointEntry139
import Binary57.JointEntry140
import Binary57.JointEntry141
import Binary57.JointEntry142
import Binary57.JointEntry143
import Binary57.JointEntry144
import Binary57.JointEntry145
import Binary57.JointEntry146
import Binary57.JointEntry147
import Binary57.JointEntry148
import Binary57.JointEntry149
import Binary57.JointEntry150
import Binary57.JointEntry151
import Binary57.JointEntry152
import Binary57.JointEntry153
import Binary57.JointEntry154
namespace Binary57.LocalPrices.FamilyFifteen03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck
private theorem row0 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![23688,33009,56441] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry133.model,by decide +kernel,Or.inl ⟨JointEntry133.certificate,JointEntry133.checked⟩⟩
  · exact ⟨JointEntry134.model,by decide +kernel,Or.inl ⟨JointEntry134.certificate,JointEntry134.checked⟩⟩


private theorem row1 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![28812,33009,61565] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry139.model,by decide +kernel,Or.inl ⟨JointEntry139.certificate,JointEntry139.checked⟩⟩
  · exact ⟨JointEntry140.model,by decide +kernel,Or.inl ⟨JointEntry140.certificate,JointEntry140.checked⟩⟩


private theorem row2 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![8256,19757,28013] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry149.model,by decide +kernel,Or.inl ⟨JointEntry149.certificate,JointEntry149.checked⟩⟩
  · exact ⟨JointEntry150.model,by decide +kernel,Or.inl ⟨JointEntry150.certificate,JointEntry150.checked⟩⟩


private theorem row3 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![8256,53309,61565] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry153.model,by decide +kernel,Or.inl ⟨JointEntry153.certificate,JointEntry153.checked⟩⟩
  · exact ⟨JointEntry154.model,by decide +kernel,Or.inl ⟨JointEntry154.certificate,JointEntry154.checked⟩⟩


private theorem row4 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![8256,33009,41137] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry151.model,by decide +kernel,Or.inl ⟨JointEntry151.certificate,JointEntry151.checked⟩⟩
  · exact ⟨JointEntry152.model,by decide +kernel,Or.inl ⟨JointEntry152.certificate,JointEntry152.checked⟩⟩


private theorem row5 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![7649,28013,28812] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry145.model,by decide +kernel,Or.inl ⟨JointEntry145.certificate,JointEntry145.checked⟩⟩
  · exact ⟨JointEntry146.model,by decide +kernel,Or.inl ⟨JointEntry146.certificate,JointEntry146.checked⟩⟩


private theorem row6 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![7649,33009,40208] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry147.model,by decide +kernel,Or.inl ⟨JointEntry147.certificate,JointEntry147.checked⟩⟩
  · exact ⟨JointEntry148.model,by decide +kernel,Or.inl ⟨JointEntry148.certificate,JointEntry148.checked⟩⟩


private theorem row7 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![3140,24873,28013] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry141.model,by decide +kernel,Or.inl ⟨JointEntry141.certificate,JointEntry141.checked⟩⟩
  · exact ⟨JointEntry142.model,by decide +kernel,Or.inl ⟨JointEntry142.certificate,JointEntry142.checked⟩⟩


private theorem row8 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![3140,33009,36021] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry143.model,by decide +kernel,Or.inl ⟨JointEntry143.certificate,JointEntry143.checked⟩⟩
  · exact ⟨JointEntry144.model,by decide +kernel,Or.inl ⟨JointEntry144.certificate,JointEntry144.checked⟩⟩


private theorem row9 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![12773,23688,28013] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry129.model,by decide +kernel,Or.inl ⟨JointEntry129.certificate,JointEntry129.checked⟩⟩
  · exact ⟨JointEntry130.model,by decide +kernel,Or.inl ⟨JointEntry130.certificate,JointEntry130.checked⟩⟩


private theorem row10 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![12773,33009,45332] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry131.model,by decide +kernel,Or.inl ⟨JointEntry131.certificate,JointEntry131.checked⟩⟩
  · exact ⟨JointEntry132.model,by decide +kernel,Or.inl ⟨JointEntry132.certificate,JointEntry132.checked⟩⟩


private theorem row11 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![28013,40208,61565] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry135.model,by decide +kernel,Or.inl ⟨JointEntry135.certificate,JointEntry135.checked⟩⟩
  · exact ⟨JointEntry136.model,by decide +kernel,Or.inl ⟨JointEntry136.certificate,JointEntry136.checked⟩⟩


private theorem row12 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![28013,45332,56441] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 25):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry137.model,by decide +kernel,Or.inl ⟨JointEntry137.certificate,JointEntry137.checked⟩⟩
  · exact ⟨JointEntry138.model,by decide +kernel,Or.inl ⟨JointEntry138.certificate,JointEntry138.checked⟩⟩

theorem arithmetic : (survivors14.map Prod.fst).all (fun a=>
    (survivors14.map Prod.fst).all (fun b=>whole a b))=true:=by
  have f : wholeFast=whole:=by funext a b; exact whole_fast a b
  rw [←f]
  have partition : survivors14.map Prod.fst = [547, 3140, 3687] ++ [4517, 4998, 7649] ++ [8130, 8256, 11815] ++ [12773, 13254, 16745] ++ [17226, 19757, 20238] ++ [20684, 21231, 23688] ++ [24235, 24873, 25354] ++ [28013, 28494, 28812] ++ [29359, 32491, 33009] ++ [33490, 36021, 36502] ++ [37751, 40208, 40755] ++ [41137, 41618, 44277] ++ [44758, 45332, 45879] ++ [48464, 49011, 50107] ++ [52700, 53309, 56441] ++ [56922, 58363, 61375] ++ [61565, 62046, 64569] ++ [65050] := by decide
  nth_rw 1 [partition]
  simp only [List.all_append,fastPart0,fastPart1,fastPart2,fastPart3,fastPart4,fastPart5,fastPart6,fastPart7,fastPart8,fastPart9,fastPart10,fastPart11,fastPart12,fastPart13,fastPart14,fastPart15,fastPart16,fastPart17,Bool.true_and]
theorem resolve_pair (a b:ℕ) (ha:(a,b)∈residual) (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![a,b,a^^^b] e J ∧ JointOutcome J :=by
  have split:∀ a b:ℕ,(a,b)∈residual→(a,b)=(23688,33009) ∨ (a,b)=(28812,33009) ∨ (a,b)=(8256,19757) ∨ (a,b)=(8256,53309) ∨ (a,b)=(8256,33009) ∨ (a,b)=(7649,28013) ∨ (a,b)=(7649,33009) ∨ (a,b)=(3140,24873) ∨ (a,b)=(3140,33009) ∨ (a,b)=(12773,23688) ∨ (a,b)=(12773,33009) ∨ (a,b)=(28013,40208) ∨ (a,b)=(28013,45332):=by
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

end Binary57.LocalPrices.FamilyFifteen03
