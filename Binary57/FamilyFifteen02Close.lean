import Binary57.FamilyFifteen02JointData
import Binary57.FamilyFifteen02JointMemo
import Binary57.FamilyFifteen02JointPart00
import Binary57.FamilyFifteen02JointPart01
import Binary57.FamilyFifteen02JointPart02
import Binary57.FamilyFifteen02JointPart03
import Binary57.FamilyFifteen02JointPart04
import Binary57.FamilyFifteen02JointPart05
import Binary57.FamilyFifteen02JointPart06
import Binary57.FamilyFifteen02JointPart07
import Binary57.FamilyFifteen02JointPart08
import Binary57.FamilyFifteen02JointPart09
import Binary57.FamilyFifteen02JointPart10
import Binary57.FamilyFifteen02JointPart11
import Binary57.FamilyFifteen02JointPart12
import Binary57.FamilyFifteen02JointPart13
import Binary57.FamilyFifteen02JointPart14
import Binary57.FamilyFifteen02JointPart15
import Binary57.FamilyFifteen02JointPart16
import Binary57.FamilyFifteen02JointPart17
import Binary57.JointEntry105
import Binary57.JointEntry106
import Binary57.JointEntry107
import Binary57.JointEntry108
import Binary57.JointEntry109
import Binary57.JointEntry110
import Binary57.JointEntry111
import Binary57.JointEntry112
import Binary57.JointEntry113
import Binary57.JointEntry114
import Binary57.JointEntry115
import Binary57.JointEntry116
import Binary57.JointEntry117
import Binary57.JointEntry118
import Binary57.JointEntry119
import Binary57.JointEntry120
import Binary57.JointEntry121
import Binary57.JointEntry122
import Binary57.JointEntry123
import Binary57.JointEntry124
import Binary57.JointEntry125
import Binary57.JointEntry126
import Binary57.JointEntry127
import Binary57.JointEntry128
namespace Binary57.LocalPrices.FamilyFifteen02
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck
private theorem row0 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![15526,49826,65028] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry111.model,by decide +kernel,Or.inl ⟨JointEntry111.certificate,JointEntry111.checked⟩⟩
  · exact ⟨JointEntry112.model,by decide +kernel,Or.inl ⟨JointEntry112.certificate,JointEntry112.checked⟩⟩


private theorem row1 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![15526,34308,47778] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry107.model,by decide +kernel,Or.inl ⟨JointEntry107.certificate,JointEntry107.checked⟩⟩
  · exact ⟨JointEntry108.model,by decide +kernel,Or.inl ⟨JointEntry108.certificate,JointEntry108.checked⟩⟩


private theorem row2 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![15526,33484,48746] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry105.model,by decide +kernel,Or.inl ⟨JointEntry105.certificate,JointEntry105.checked⟩⟩
  · exact ⟨JointEntry106.model,by decide +kernel,Or.inl ⟨JointEntry106.certificate,JointEntry106.checked⟩⟩


private theorem row3 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![15526,55698,58676] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry113.model,by decide +kernel,Or.inl ⟨JointEntry113.certificate,JointEntry113.checked⟩⟩
  · exact ⟨JointEntry114.model,by decide +kernel,Or.inl ⟨JointEntry114.certificate,JointEntry114.checked⟩⟩


private theorem row4 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![15526,56666,57852] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry115.model,by decide +kernel,Or.inl ⟨JointEntry115.certificate,JointEntry115.checked⟩⟩
  · exact ⟨JointEntry116.model,by decide +kernel,Or.inl ⟨JointEntry116.certificate,JointEntry116.checked⟩⟩


private theorem row5 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![15526,39420,42330] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry109.model,by decide +kernel,Or.inl ⟨JointEntry109.certificate,JointEntry109.checked⟩⟩
  · exact ⟨JointEntry110.model,by decide +kernel,Or.inl ⟨JointEntry110.certificate,JointEntry110.checked⟩⟩


private theorem row6 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![23702,34052,55698] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry119.model,by decide +kernel,Or.inl ⟨JointEntry119.certificate,JointEntry119.checked⟩⟩
  · exact ⟨JointEntry120.model,by decide +kernel,Or.inl ⟨JointEntry120.certificate,JointEntry120.checked⟩⟩


private theorem row7 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![23702,33228,56666] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry117.model,by decide +kernel,Or.inl ⟨JointEntry117.certificate,JointEntry117.checked⟩⟩
  · exact ⟨JointEntry118.model,by decide +kernel,Or.inl ⟨JointEntry118.certificate,JointEntry118.checked⟩⟩


private theorem row8 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![23702,41362,64772] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry123.model,by decide +kernel,Or.inl ⟨JointEntry123.certificate,JointEntry123.checked⟩⟩
  · exact ⟨JointEntry124.model,by decide +kernel,Or.inl ⟨JointEntry124.certificate,JointEntry124.checked⟩⟩


private theorem row9 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![23702,47778,58932] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry125.model,by decide +kernel,Or.inl ⟨JointEntry125.certificate,JointEntry125.checked⟩⟩
  · exact ⟨JointEntry126.model,by decide +kernel,Or.inl ⟨JointEntry126.certificate,JointEntry126.checked⟩⟩


private theorem row10 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![23702,48746,58108] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry127.model,by decide +kernel,Or.inl ⟨JointEntry127.certificate,JointEntry127.checked⟩⟩
  · exact ⟨JointEntry128.model,by decide +kernel,Or.inl ⟨JointEntry128.certificate,JointEntry128.checked⟩⟩


private theorem row11 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![23702,39676,50794] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl
  · exact ⟨JointEntry121.model,by decide +kernel,Or.inl ⟨JointEntry121.certificate,JointEntry121.checked⟩⟩
  · exact ⟨JointEntry122.model,by decide +kernel,Or.inl ⟨JointEntry122.certificate,JointEntry122.checked⟩⟩

theorem arithmetic : (survivors14.map Prod.fst).all (fun a=>
    (survivors14.map Prod.fst).all (fun b=>whole a b))=true:=by
  have f : wholeFast=whole:=by funext a b; exact whole_fast a b
  rw [←f]
  have partition : survivors14.map Prod.fst = [768, 1224, 1992] ++ [6192, 7416, 8286] ++ [9366, 10134, 14446] ++ [15214, 15526, 16294] ++ [16494, 17574, 18342] ++ [22622, 23390, 23702] ++ [24470, 24624, 25392] ++ [25848, 31488, 32712] ++ [33228, 33484, 34052] ++ [34308, 39420, 39676] ++ [41362, 41618, 42330] ++ [42586, 47522, 47778] ++ [48490, 48746, 49570] ++ [49826, 50538, 50794] ++ [55698, 55954, 56666] ++ [56922, 57852, 58108] ++ [58676, 58932, 64772] ++ [65028] := by decide
  nth_rw 1 [partition]
  simp only [List.all_append,fastPart0,fastPart1,fastPart2,fastPart3,fastPart4,fastPart5,fastPart6,fastPart7,fastPart8,fastPart9,fastPart10,fastPart11,fastPart12,fastPart13,fastPart14,fastPart15,fastPart16,fastPart17,Bool.true_and]
theorem resolve_pair (a b:ℕ) (ha:(a,b)∈residual) (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![a,b,a^^^b] e J ∧ JointOutcome J :=by
  have split:∀ a b:ℕ,(a,b)∈residual→(a,b)=(15526,49826) ∨ (a,b)=(15526,34308) ∨ (a,b)=(15526,33484) ∨ (a,b)=(15526,55698) ∨ (a,b)=(15526,56666) ∨ (a,b)=(15526,39420) ∨ (a,b)=(23702,34052) ∨ (a,b)=(23702,33228) ∨ (a,b)=(23702,41362) ∨ (a,b)=(23702,47778) ∨ (a,b)=(23702,48746) ∨ (a,b)=(23702,39676):=by
    intro a b r
    simpa only [residual,List.mem_cons,List.not_mem_nil,or_false] using r
  rcases split a b ha with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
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

end Binary57.LocalPrices.FamilyFifteen02
