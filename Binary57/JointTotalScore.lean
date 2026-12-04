import Binary57.JointScoreBound
namespace Binary57.LocalPrices.JointCheck
open Binary58 BinaryBasics CodeArithmetic Chart Marks HyperScores
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} (M:MassModel D v)

theorem total_score (A:Model) (J:ChartMatches M A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤44) (b11:11≤Binary60.lines C Finset.univ)
    (hit:∀ i:Point,A.chosen=some i→∃ r:Word 2,D.ht (M.coord (point i)) r=4)
    (sq:∀ i:Point,A.otherSingular i=true ↔
      ∃ k:Point,A.chosen=some k ∧ D.qBase (M.coord (point i)+M.coord (point k))=0)
    (H:Point→Word 2→Fin 5) (E:Point→(Fin 4≃Word 2))
    (hv:∀ i r,((H i r).val:ℤ)=D.ht (M.coord (point i)) r) :
    (∑ i:Point,score A i (sortedQuad (H i) (E i)))≤A.bound := by
  have root:=chart_rootCube M A J hk hd ev hf hi br hr empty
  have eq:(∑ i:Point,score A i (sortedQuad (H i) (E i)))=
      ∑ i:Point,∑ r:Word 2,
        let t:=time (D.qBase (M.coord (point i))) (D.ht (M.coord (point i)) r)
        t^3+(if A.otherSingular i then 3 else 0)*t*(t-1) :=
    Finset.sum_congr rfl (fun i _=>score_eval M A J i (H i) (E i) (hv i))
  rw [eq]
  unfold Model.bound
  rw [root]
  cases a:A.chosen with
  | none =>
    simp only [a]
    have off (i:Point):A.otherSingular i=false:=by
      cases hi:A.otherSingular i
      · rfl
      · obtain ⟨k,contr,_⟩:=(sq i).mp hi
        simp only [a,reduceCtorEq] at contr
    simp only [off,Bool.false_eq_true,ite_false,zero_mul,add_zero]
    let f (x:Word 6):ℤ:=∑ r:Word 2,time (D.qBase x) (D.ht x r)^3
    change (∑ i:Point,f (M.coord (point i)))≤_
    rw [sum_nonzero (fun x=>f (M.coord x)),M.sum_off]
    have tt (x:Word 6) (r:Word 2):time (D.qBase x) (D.ht x r)=tval (D.word x r).val:=by
      rw [time_at ev,D.q_descends hk ev (by omega)]
      rfl
    have decomp:=D.sum_off_radical (fun x=>tval x.val^3)
    have g (x:Word 6):f x=∑ r:Word 2,tval (D.word x r).val^3:=by unfold f; simp only [tt]
    simp only [g]
    have c: (∑ x∈Finset.univ.erase (0:C), tval x.val^3)=6117-24*Binary60.lines C Finset.univ:=
      (shifted_nonzero hk hf hi ev).2.2
    rw [c] at decomp
    change _=(∑ x∈Finset.univ.erase (0:Word 6),∑ r:Word 2,tval (D.word x r).val^3)+D.rootCube at decomp
    omega
  | some k =>
    simp only [a]
    have sgn (i:Point):(if A.otherSingular i then (3:ℤ) else 0)=
        3*S (D.qBase (M.coord (point i)+M.coord (point k))) := by
      have iff':A.otherSingular i=true↔D.qBase (M.coord (point i)+M.coord (point k))=0:=by
        rw [sq i]
        simp only [a,Option.some.injEq]
        exact ⟨fun ⟨j,jk,h⟩=>by rwa [←jk] at h,fun h=>⟨k,rfl,h⟩⟩
      rcases Binary60.Low.bitCases (D.qBase (M.coord (point i)+M.coord (point k))) with z|o
      · rw [iff'.mpr z,z]
        decide
      · cases h:A.otherSingular i
        · rw [o]; decide
        · exact (zero_ne_one ((iff'.mp h).symm.trans o)).elim
    simp only [sgn]
    obtain ⟨r,hr4⟩:=hit k a
    have tn:tval (D.word (M.coord (point k)) r).val=8:=by
      rw [time_at ev,D.q_descends hk ev (by omega)]
      change time (D.qBase (M.coord (point k))) (D.ht (M.coord (point k)) r)=8
      have ht:=D.ht_point hk ev (by omega) (M.coord (point k)) r
      have cap:=D.large_cap42 hk hd ev hf hi br hr empty
        (by rw [J.marks]; have t:=J.two; tauto) top (D.word (M.coord (point k)) r)
      rw [hr4] at ht ⊢
      have v: (D.qBase (M.coord (point k))).val≤1:=Nat.le_of_lt_succ (ZMod.val_lt _)
      unfold time
      omega
    let f (x:Word 6):ℤ:=∑ r:Word 2,
      let t:=time (D.qBase x) (D.ht x r)
      t^3+3*S (D.qBase (x+M.coord (point k)))*t*(t-1)
    change (∑ i:Point,f (M.coord (point i)))≤_
    rw [sum_nonzero (fun x=>f (M.coord x)),M.sum_off]
    have h:=D.eight_score_chart hk hd ev hf hi br hr empty top (M.coord (point k)) r tn
    change (∑ x∈Finset.univ.erase 0,f x)≤_ at h
    rwa [M.off _ (point_ne k),←J.height 0 k] at h

end Binary57.LocalPrices.JointCheck
