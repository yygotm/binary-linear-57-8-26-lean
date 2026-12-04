import Binary57.JointCanonical
import Binary57.FamilyFifteen04N14
import Binary57.JointEntry045
import Binary57.JointEntry046
import Binary57.JointEntry047
import Binary57.JointEntry048
import Binary57.JointEntry049
import Binary57.JointEntry050
namespace Binary57.LocalPrices.FamilyFifteen04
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
    ∃ J:Model,ModelMatches index sizes ![31063,44623,55064] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none):=by decide +kernel
  rcases inList e he with rfl
  · exact ⟨JointEntry050.model,by decide +kernel,Or.inl ⟨JointEntry050.certificate,JointEntry050.checked⟩⟩


private theorem row1 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![31063,35728,62151] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none):=by decide +kernel
  rcases inList e he with rfl
  · exact ⟨JointEntry049.model,by decide +kernel,Or.inl ⟨JointEntry049.certificate,JointEntry049.checked⟩⟩


private theorem row2 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![23688,44623,62151] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none):=by decide +kernel
  rcases inList e he with rfl
  · exact ⟨JointEntry046.model,by decide +kernel,Or.inl ⟨JointEntry046.certificate,JointEntry046.checked⟩⟩


private theorem row3 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![23688,42703,64071] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none):=by decide +kernel
  rcases inList e he with rfl
  · exact ⟨JointEntry045.model,by decide +kernel,Or.inl ⟨JointEntry045.certificate,JointEntry045.checked⟩⟩


private theorem row4 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![29143,42703,55064] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none):=by decide +kernel
  rcases inList e he with rfl
  · exact ⟨JointEntry048.model,by decide +kernel,Or.inl ⟨JointEntry048.certificate,JointEntry048.checked⟩⟩


private theorem row5 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![29143,35728,64071] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none):=by decide +kernel
  rcases inList e he with rfl
  · exact ⟨JointEntry047.model,by decide +kernel,Or.inl ⟨JointEntry047.certificate,JointEntry047.checked⟩⟩

def residual : List (ℕ×ℕ):=[(31063,44623), (31063,35728), (23688,44623), (23688,42703), (29143,42703), (29143,35728)]
def whole (a b:ℕ):Bool :=
  if a≤b ∧ (b≤a^^^b) ∧ a^^^b∈survivors14.map Prod.fst then
    decide (profileBudget data sizes < (∑ g:Fin 3,lower (sizes g) (![a,b,a^^^b] g))+
      highTotal index sizes ![a,b,a^^^b] roots ∨ (a,b)∈residual)
  else true

theorem arithmetic : (survivors14.map Prod.fst).all (fun a=>
    (survivors14.map Prod.fst).all (fun b=>whole a b))=true :=by decide +kernel

theorem resolve_pair (a b:ℕ) (ha:(a,b)∈residual) (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![a,b,a^^^b] e J ∧ JointOutcome J :=by
  have split:∀ a b:ℕ,(a,b)∈residual→(a,b)=(31063,44623) ∨ (a,b)=(31063,35728) ∨ (a,b)=(23688,44623) ∨ (a,b)=(23688,42703) ∨ (a,b)=(29143,42703) ∨ (a,b)=(29143,35728):=by
    intro a b r
    simpa only [residual,List.mem_cons,List.not_mem_nil,or_false] using r
  rcases split a b ha with hh | hh | hh | hh | hh | hh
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

end Binary57.LocalPrices.FamilyFifteen04
