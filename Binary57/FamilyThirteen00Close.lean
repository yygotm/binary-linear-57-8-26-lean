import Binary57.JointCanonical
import Binary57.FamilyThirteen00N12
import Binary57.FamilyThirteen00N16
import Binary57.JointEntry000
import Binary57.JointEntry001
import Binary57.JointEntry002
import Binary57.JointEntry003
import Binary57.JointEntry004
import Binary57.JointEntry005
import Binary57.JointEntry006
import Binary57.JointEntry007
import Binary57.JointEntry008
import Binary57.JointEntry009
import Binary57.JointEntry010
import Binary57.JointEntry011
namespace Binary57.LocalPrices.FamilyThirteen00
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
    ∃ J:Model,ModelMatches index sizes ![54285,54285,0] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 48) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry009.model,by decide +kernel,Or.inl ⟨JointEntry009.certificate,JointEntry009.checked⟩⟩
  · exact ⟨JointEntry010.model,by decide +kernel,Or.inl ⟨JointEntry010.certificate,JointEntry010.checked⟩⟩
  · exact ⟨JointEntry011.model,by decide +kernel,Or.inl ⟨JointEntry011.certificate,JointEntry011.checked⟩⟩


private theorem row1 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![46909,46909,0] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 48) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry003.model,by decide +kernel,Or.inl ⟨JointEntry003.certificate,JointEntry003.checked⟩⟩
  · exact ⟨JointEntry004.model,by decide +kernel,Or.inl ⟨JointEntry004.certificate,JointEntry004.checked⟩⟩
  · exact ⟨JointEntry005.model,by decide +kernel,Or.inl ⟨JointEntry005.certificate,JointEntry005.checked⟩⟩


private theorem row2 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![44045,44045,0] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 48) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry000.model,by decide +kernel,Or.inl ⟨JointEntry000.certificate,JointEntry000.checked⟩⟩
  · exact ⟨JointEntry001.model,by decide +kernel,Or.inl ⟨JointEntry001.certificate,JointEntry001.checked⟩⟩
  · exact ⟨JointEntry002.model,by decide +kernel,Or.inl ⟨JointEntry002.certificate,JointEntry002.checked⟩⟩


private theorem row3 (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![53053,53053,0] e J ∧ JointOutcome J :=by
  have inList:∀ e:Option Point,Eligible data e→e=(none) ∨ e=(some 48) ∨ e=(some 49):=by decide +kernel
  rcases inList e he with rfl | rfl | rfl
  · exact ⟨JointEntry006.model,by decide +kernel,Or.inl ⟨JointEntry006.certificate,JointEntry006.checked⟩⟩
  · exact ⟨JointEntry007.model,by decide +kernel,Or.inl ⟨JointEntry007.certificate,JointEntry007.checked⟩⟩
  · exact ⟨JointEntry008.model,by decide +kernel,Or.inl ⟨JointEntry008.certificate,JointEntry008.checked⟩⟩

def residual : List (ℕ×ℕ):=[(54285,54285), (46909,46909), (44045,44045), (53053,53053)]
def whole (a b:ℕ):Bool :=
  if a≤b ∧ True ∧ a^^^b∈survivors12.map Prod.fst then
    decide (profileBudget data sizes < (∑ g:Fin 3,lower (sizes g) (![a,b,a^^^b] g))+
      highTotal index sizes ![a,b,a^^^b] roots ∨ (a,b)∈residual)
  else true

theorem arithmetic : (survivors16.map Prod.fst).all (fun a=>
    (survivors16.map Prod.fst).all (fun b=>whole a b))=true :=by decide +kernel

theorem resolve_pair (a b:ℕ) (ha:(a,b)∈residual) (e:Option Point) (he:Eligible data e):
    ∃ J:Model,ModelMatches index sizes ![a,b,a^^^b] e J ∧ JointOutcome J :=by
  have split:∀ a b:ℕ,(a,b)∈residual→(a,b)=(54285,54285) ∨ (a,b)=(46909,46909) ∨ (a,b)=(44045,44045) ∨ (a,b)=(53053,53053):=by
    intro a b r
    simpa only [residual,List.mem_cons,List.not_mem_nil,or_false] using r
  rcases split a b ha with hh | hh | hh | hh
  · cases hh
    exact row0 e he
  · cases hh
    exact row1 e he
  · cases hh
    exact row2 e he
  · cases hh
    exact row3 e he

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

end Binary57.LocalPrices.FamilyThirteen00
