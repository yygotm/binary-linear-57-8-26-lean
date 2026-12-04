import Binary57.NineOneWordChart
import Binary57.NineOneSharpPair
import Binary57.NineOneInsideTotals
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option linter.constructorNameAsVariable false
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem chart_position (ev:∀ x:C,2∣wt x.val) (p:F) (y:Word 4) (b:F) (r:Word 2):
    (M.chartWord p y b r).val M.G.p=p := M.single_mark_bit ev b p y r

theorem section_card_odd (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (k:F):
    (∑ x:C,if x.val M.G.p=k then bitOdd x.val else 0)=(if k=0 then 64 else 48) := by
  rw [M.chart_sum]
  have e (p:F) (y:Word 4) (b:F) (r:Word 2):
      (if (M.chartWord p y b r).val M.G.p=k then bitOdd (M.chartWord p y b r).val else 0)=
        if p=k ∧ anis (bits2 b p)+hyp4 y=0 then (1:ℤ) else 0 := by
    rw [M.chart_position ev]
    have h:=odd_sign ev (M.chartWord p y b r)
    change 2*bitOdd (M.chartWord p y b r).val=1+sign (halfBit (M.chartWord p y b r).val) at h
    rw [M.chart_q hk ev br] at h
    by_cases j:p=k
    · subst p
      rcases Binary60.Low.bitCases (anis (bits2 b k)+hyp4 y) with q|q
      · rw [q,show sign (0:F)=1 by decide] at h
        simp only [q,eq_self,and_self,ite_true]
        omega
      · rw [q,show sign (1:F)= -1 by decide] at h
        simp only [q,one_ne_zero,eq_self,and_false,ite_true,ite_false]
        omega
    · simp only [j,false_and,ite_false]
  simp only [e]
  exact (by decide +kernel : ∀ k:F, (∑ p:F,∑ y:Word 4,∑ b:F,∑ r:Word 2,
    if p=k ∧ anis (bits2 b p)+hyp4 y=0 then (1:ℤ) else 0)=(if k=0 then 64 else 48)) k

theorem section_card (ev:∀ x:C,2∣wt x.val) (k:F):
    (∑ x:C,if x.val M.G.p=k then (1:ℤ) else 0)=128 := by
  rw [M.chart_sum]
  simp only [M.chart_position ev]
  exact (by decide +kernel : ∀ k:F,
    (∑ p:F,∑ _y:Word 4,∑ _b:F,∑ _r:Word 2,if p=k then (1:ℤ) else 0)=128) k

 

theorem peak_transverse (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=9) (six:D.aConst M.G.z=6) (c:C) (w42:wt c.val=42) :
    ∃ u:C,u.val M.G.p=0 ∧ dot u.val c.val=1 := by
  have mark: c.val M.G.p=0:=(M.peak_inside hk hd ev hf hi br hr m six c w42).1
  obtain ⟨⟨p,y,b,r⟩,rfl⟩:=M.wordChart.surjective c
  change (M.chartWord p y b r).val M.G.p=0 at mark
  rw [M.chart_position ev] at mark
  subst p
  have yn:y≠0:=by
    intro e; subst y
    have n:M.chartWord 0 0 b r≠0:=by
      intro zero; change wt (M.chartWord 0 0 b r).val=42 at w42
      rw [zero] at w42
      exact (by decide : wt (0:Word 57)≠42) w42
    have t:=M.y_zero_height hk hd ev br m six b r n
    have ht:=four_height (ev (M.chartWord 0 0 b r))
    change wt (M.chartWord 0 0 b r).val=42 at w42
    change 4*height (M.chartWord 0 0 b r).val=(wt (M.chartWord 0 0 b r).val:ℤ)-28+2*((halfBit (M.chartWord 0 0 b r).val).val:ℤ) at ht
    rw [t,w42] at ht
    omega
  obtain ⟨y',ey⟩:∃ y':Word 4,wPair y' y=1:=
    (by decide +kernel : ∀ y:Word 4,y≠0→∃ y':Word 4,wPair y' y=1) y yn
  let u:=M.chartWord 0 y' 0 0
  let v:=M.chartWord 0 y b r
  refine ⟨u,M.chart_position ev _ _ _ _,?_⟩
  change dot u.val v.val=1
  have sum:u+v=M.chartWord 0 (y'+y) b r := by
    change D.coords (M.e (bits2 0 0,y'),0)+D.coords (M.e (bits2 b 0,y),r)=_
    rw [←map_add,Prod.mk_add_mk,zero_add,←map_add,Prod.mk_add_mk,show bits2 0 0=0 by decide,zero_add]
    rfl
  have law:=halfBit_add ev u v
  rw [sum,M.chart_q hk ev br,M.chart_q hk ev br,M.chart_q hk ev br,
    show anis (bits2 0 0)=0 by decide,zero_add] at law
  have h:∀ x y:Word 4,hyp4 (x+y)=hyp4 x+hyp4 y+wPair x y:=by decide +kernel
  rw [h,ey] at law
  have e:anis (bits2 b 0)+(hyp4 y'+hyp4 y+1)=
      anis (bits2 b 0)+(hyp4 y'+hyp4 y+dot u.val v.val):=by
    simpa only [add_comm,add_assoc,add_left_comm] using law
  exact (add_left_cancel (add_left_cancel e)).symm

private theorem filter_erase_local {α:Type*} [DecidableEq α] (S:Finset α) (a:α)
    (p:α→Prop) [DecidablePred p] : (S.erase a).filter p=(S.filter p).erase a := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_erase]
  tauto

private theorem erase_zero_sum {α:Type*} [DecidableEq α] (P:Finset α) (x:α) (f:α→ℤ)
    (z:f x=0):(∑ j∈P.erase x,f j)=∑ j∈P,f j := by
  apply Finset.sum_subset (Finset.erase_subset _ _)
  intro y hy no
  have e:y=x:=by
    by_contra neq
    exact no (Finset.mem_erase.mpr ⟨neq,hy⟩)
  exact e.symm ▸ z

theorem both_odd_by_section (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (c:C) (c0:c.val M.G.p=0) (qc:halfBit c.val=1)
    (u:C) (up:u.val M.G.p=0) (uc:dot u.val c.val=1)
    (j:Fin 57) (hj:c.val j≠0) (k:F):
    let S:=((Binary58.half C j).erase 0).filter (fun x:C=>x.val M.G.p=k)
    (∑ x∈S,bitOdd x.val*bitOdd (x+c).val)=(if k=0 then 16 else 8) := by
  dsimp only
  let A:=Binary58.half C j
  let P:=A.filter (fun x:C=>x.val M.G.p=k)
  let S:=(A.erase 0).filter (fun x:C=>x.val M.G.p=k)
  let I (x:C):ℤ:=if x.val M.G.p=k then 1 else 0
  let qx (x:C):ℤ:=bitOdd x.val
  let D (x:C):ℤ:=if dot x.val c.val=0 then 1 else 0
  have s (x:C):(x+c).val M.G.p=x.val M.G.p:=by
    change x.val M.G.p+c.val M.G.p=x.val M.G.p
    rw [c0,add_zero]
  have d (x:C):D (x+c)=D x:=by
    unfold D
    rw [Submodule.coe_add,dot_add_left,Symplectic.alternating ev c,add_zero]
  have shift (x:C):I (x+u)*D (x+u)=I x*(1-D x):=by
    unfold I D
    simp only [Submodule.coe_add,Pi.add_apply,up,add_zero,dot_add_left,uc]
    rcases Binary60.Low.bitCases (dot x.val c.val) with a|a <;>
      simp only [a,zero_add,one_ne_zero,show (1:F)+1=0 by decide,eq_self,ite_true,ite_false,sub_zero,sub_self,mul_one,mul_zero]
  have filterSum (f:C→ℤ):(∑ x∈A,(if x.val M.G.p=k then f x else 0))=∑ x∈P,f x := by
    exact (Finset.sum_filter (s:=A) (p:=fun x=>x.val M.G.p=k) (f:=f)).symm
  have d32:(∑ x∈P,D x)=32:=by
    have ch:=Equiv.sum_comp (Equiv.addRight u) (fun x:C=>I x*D x)
    change (∑ x:C,I (x+u)*D (x+u))=_ at ch
    simp only [shift,mul_sub,mul_one,Finset.sum_sub_distrib] at ch
    have i128:(∑ x:C,I x)=128:=M.section_card ev k
    rw [i128] at ch
    have split:=split_sum c j hj (fun x=>I x*D x)
    have eq (x:C):I (x+c)=I x:=by unfold I; rw [s]
    have l (x:C):I x*D x=if x.val M.G.p=k then D x else 0:=by
      unfold I
      split <;> simp
    change (∑ x:C,I x*D x)=(∑ x∈A,(I x*D x+I (x+c)*D (x+c))) at split
    rw [Finset.sum_add_distrib] at split
    simp only [eq,d,l,filterSum] at split
    simp only [l] at ch
    omega
  have o (x:C):qx x+qx (x+c)=D x+2*(qx x*qx (x+c)):=by
    have H:=halfBit_add ev x c
    rw [qc] at H
    have f (x:C):qx x=if halfBit x.val=0 then 1 else 0:=by
      have h:=odd_sign ev x
      change 2*qx x=1+sign (halfBit x.val) at h
      rcases Binary60.Low.bitCases (halfBit x.val) with a|a <;> rw [a] at h <;>
        simp only [show sign (0:F)=1 by decide,show sign (1:F)= -1 by decide] at h <;> simp [a] <;> omega
    rw [f,f,H]
    exact (by decide : ∀ a b:F,
      (if a=0 then (1:ℤ) else 0)+(if a+1+b=0 then 1 else 0)=
        (if b=0 then 1 else 0)+2*((if a=0 then 1 else 0)*(if a+1+b=0 then 1 else 0))) _ _
  have counts:=split_sum c j hj (fun x=>if x.val M.G.p=k then qx x else 0)
  have pair (x:C):(if x.val M.G.p=k then qx x else 0)+(if (x+c).val M.G.p=k then qx (x+c) else 0)=
      if x.val M.G.p=k then qx x+qx (x+c) else 0 := by
    rw [s]
    split <;> simp
  change _=(∑ x∈A,((if x.val M.G.p=k then qx x else 0)+(if (x+c).val M.G.p=k then qx (x+c) else 0))) at counts
  simp only [pair,filterSum] at counts
  have eq:((∑ x∈P,(qx x+qx (x+c))))=(∑ x∈P,D x)+2*(∑ x∈P,qx x*qx (x+c)):= by
    rw [Finset.sum_congr rfl (fun x _=>o x),Finset.sum_add_distrib,←Finset.mul_sum]
  change (∑ x:C,if x.val M.G.p=k then bitOdd x.val else 0)=(∑ x∈P,(qx x+qx (x+c))) at counts
  rw [M.section_card_odd hk ev br k,eq,d32] at counts
  have e:S=P.erase 0 :=
    filter_erase_local A (0:C) (fun x=>x.val M.G.p=k)
  have z:qx 0*qx (0+c)=0:=by
    rw [zero_add]
    have h:=odd_sign ev c
    change 2*qx c=1+sign (halfBit c.val) at h
    rw [qc,show sign (1:F)= -1 by decide] at h
    rw [show qx c=0 by omega,mul_zero]
  have cut:=erase_zero_sum P (0:C) (fun x=>qx x*qx (x+c)) z
  change (∑ x∈S,qx x*qx (x+c))=_
  rw [e,cut]
  by_cases h:k=0 <;> simp only [h,ite_true,ite_false] at counts ⊢ <;> omega

end Binary57.Chart.OneProjection
