import Binary57.JointScoreTransport
namespace Binary57.LocalPrices.JointCheck
open Binary58 BinaryBasics CodeArithmetic Chart Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1950000

variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} (M:MassModel D v)

theorem chart_rootCube (A:Model) (J:ChartMatches M A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) :
    (List.ofFn (fun g:Group=>(2*root A g+1)^3)).sum=D.rootCube := by
  have two : D.nConst=13 ∨ D.nConst=15:=J.marks ▸ J.two
  rw [D.rootCube_value hk hd ev hf hi br hr empty two,J.marks]
  have fs:=D.large_frequency hk hd ev hf hi br hr empty (by omega)
  have n : List.ofFn A.size=[(D.group (dotHom r01)).card,(D.group (dotHom r10)).card,(D.group (dotHom r11)).card] := by
    simp only [List.ofFn_succ,List.ofFn_zero,J.size]
    rfl
  let f (s:ℕ):ℤ:=(2*((29-(A.marks:ℤ)-(s:ℤ))/4)+1)^3
  rw [show (List.ofFn (fun g:Group=>(2*root A g+1)^3)).sum=((List.ofFn A.size).map f).sum by
    rw [List.map_ofFn]; rfl,n]
  rcases J.two with m|m
  · rw [if_pos m]
    have p:=fs.2.2.1 (J.marks.trans m)
    rw [(p.map f).sum_eq]
    norm_num [f,m]
  · rw [if_neg (by omega : A.marks≠13)]
    have p:=fs.2.2.2 (J.marks.trans m)
    rw [(p.map f).sum_eq]
    norm_num [f,m]

theorem joint_budget (A:Model) (J:ChartMatches M A)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (br:delta C=112)
    (u:Group→Point→ℕ)
    (orient:∀ g i,(u g i:ℤ)=D.halfMass (M.coord (point i)) (threeDirections g) ∨
      (u g i:ℤ)=v (point i)-D.halfMass (M.coord (point i)) (threeDirections g)) :
    (∑ g:Group,∑ i:Point,(A.scalar g i).cost (u g i))=A.budget := by
  unfold Model.budget
  rw [List.sum_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro g _
  have cost (i:Point):(A.scalar g i).cost (u g i)=D.loss (M.coord (point i)) (threeDirections g):=by
    unfold ScalarRow.cost loss
    rw [J.charge,if_pos rfl,J.height,M.off _ (point_ne i)]
    rcases orient g i with e|e <;> rw [e] <;> ring
  simp only [cost]
  rw [sum_nonzero (fun x=>D.loss (M.coord x) (threeDirections g))]
  have e:=M.loss_total hk ev hi (by omega) (threeDirections g) ((by decide : ∀ g:Group,threeDirections g≠0) g)
  have h (i:Point):((A.height i:ℤ))=v (point i):=J.height 0 i
  simp only [h,J.size]
  rw [sum_nonzero (fun x=> (v x)^2)]
  change 16*(∑ x∈Finset.univ.erase 0,D.loss (M.coord x) (threeDirections g))=_ at e
  omega

theorem score_eval (A:Model) (J:ChartMatches M A) (i:Point)
    (H:Word 2→Fin 5) (E:Fin 4≃Word 2) (hv:∀ r,((H r).val:ℤ)=D.ht (M.coord (point i)) r) :
    score A i (sortedQuad H E)=∑ r:Word 2,
      let t:=time (D.qBase (M.coord (point i))) (D.ht (M.coord (point i)) r)
      t^3+(if A.otherSingular i then 3 else 0)*t*(t-1) := by
  let u:=M.coord (point i)
  have bit:((D.qBase u).val:ℤ)=(if A.q i then 1 else 0):=by
    rw [←J.q]
    cases A.q i <;> decide
  let g (j:ℤ):ℤ:=
    let t:=2*j+1-(if A.q i then 1 else 0)
    t^3+(if A.otherSingular i then 3 else 0)*t*(t-1)
  show score A i (sortedQuad H E)=_
  change (List.map (fun j:ℕ=>g j) (Quad.parts (sortedQuad H E))).sum=_
  have eq:=Fintype.sum_equiv E (fun i:Fin 4=>g ((H (E i)).val:ℤ))
    (fun r:Word 2=>g ((H r).val:ℤ)) (fun _=>rfl)
  rw [Fin.sum_univ_four] at eq
  change ((D.qBase (M.coord (point i))).val:ℤ)=_ at bit
  simpa only [Quad.parts,sortedQuad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    add_assoc,g,hv,time,bit] using eq

end Binary57.LocalPrices.JointCheck
