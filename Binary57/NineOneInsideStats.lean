import Binary57.NineOneInsideTotals
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary57.NineOneAggregate
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

def nonzeroStat {α:Type*} [Zero α] (f:C→α) (x:C):α:=if x=0 then 0 else f x
def bitStat {α:Type*} [Zero α] (j:F) (f:C→α) (x:C):α:=if halfBit x.val=j then f x else 0
def oddHeight (x:C):ℤ:=(height x.val)%2
def heightCount (j:ℤ) (x:C):ℤ:=if height x.val=j then 1 else 0

theorem inside_classify (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (cap:∀ x:C,wt x.val≤42)
    (y:Word 4) (b:F) (r:Word 2) (nz:M.chartWord 0 y b r≠0):
    let x:=M.chartWord 0 y b r
    if y=0 then height x.val=1 else
      (height x.val=0 ∨ height x.val=2 ∨ (height x.val=4 ∧ halfBit x.val=1)) := by
  dsimp only
  split <;> rename_i e
  · rw [e]
    exact M.y_zero_height hk hd ev br m six b r (e ▸ nz)
  · let x:=M.chartWord 0 y b r
    have h:=height_nonneg_word hd ev x nz
    have u:=four_height (ev x)
    change 4*height x.val=(wt x.val:ℤ)-28+2*((halfBit x.val).val:ℤ) at u
    change height x.val=0 ∨ height x.val=2 ∨ (height x.val=4 ∧ halfBit x.val=1)
    have vh:=cap x
    have i:2∣height x.val:=M.inside_even y e b r
    have q:((halfBit x.val).val:ℤ)≤1:=by exact_mod_cast Nat.le_of_lt_succ (halfBit x.val).val_lt
    have h4:height x.val≤4:=by omega
    have up:height x.val=4→halfBit x.val=1:=by
      intro h4
      apply ZMod.val_injective 2
      rw [ZMod.val_one]
      omega
    have v:height x.val=0 ∨ height x.val=2 ∨ height x.val=4:=by omega
    rcases v with v|v|v
    · exact Or.inl v
    · exact Or.inr (Or.inl v)
    · exact Or.inr (Or.inr ⟨v,up v⟩)

theorem inside_root_odd (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (cap:∀ x:C,wt x.val≤42) (j:F):
    M.sectionSum 0 (nonzeroStat (bitStat j oddHeight))=if j=0 then 3 else 4 := by
  unfold sectionSum
  have e (y:Word 4) (b:F) (r:Word 2):
      nonzeroStat (bitStat j oddHeight) (M.chartWord 0 y b r)=
        if y=0 ∧ (b≠0 ∨ r≠0) ∧ b=j then 1 else 0 := by
    have ze:M.chartWord 0 y b r=0 ↔ y=0 ∧ b=0 ∧ r=0 := by
      constructor
      · intro hz
        have chart_eq:M.wordChart (0,y,b,r)=M.wordChart (0,0,0,0):=hz.trans M.chartWord_zero.symm
        simpa only [Prod.mk.injEq,true_and,eq_self] using M.wordChart.injective chart_eq
      · rintro ⟨rfl,rfl,rfl⟩; exact M.chartWord_zero
    by_cases nz:M.chartWord 0 y b r=0
    · obtain ⟨rfl,rfl,rfl⟩:=ze.mp nz
      simp [nonzeroStat,M.chartWord_zero]
    · have t:=M.inside_classify hk hd ev br m six cap y b r nz
      simp only [nonzeroStat,if_neg nz,bitStat,oddHeight]
      dsimp only at t
      by_cases y0:y=0
      · rw [if_pos y0] at t
        rw [t,show (1:ℤ)%2=1 by decide,M.chart_q hk ev br,y0,
          (by decide : ∀ b:F,anis (bits2 b 0)+hyp4 (0:Word 4)=b)]
        have u:b≠0 ∨ r≠0:=by by_contra! h; exact nz (ze.mpr ⟨y0,h.1,h.2⟩)
        simp only [u,eq_self,true_and]
      · rw [if_neg y0] at t
        have even:(height (M.chartWord 0 y b r).val)%2=0:=by omega
        simp only [y0,false_and,ite_false,even,ite_self]
  simp only [e]
  exact (by decide +kernel : ∀ j:F,
    (∑ y:Word 4,∑ b:F,∑ r:Word 2,if y=0 ∧ (b≠0 ∨ r≠0) ∧ b=j then (1:ℤ) else 0)=
      if j=0 then 3 else 4) j

theorem inside_no_three (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (cap:∀ x:C,wt x.val≤42) (j:F):
    M.sectionSum 0 (nonzeroStat (bitStat j (heightCount 3)))=0 := by
  unfold sectionSum
  have e (y:Word 4) (b:F) (r:Word 2):
      nonzeroStat (bitStat j (heightCount 3)) (M.chartWord 0 y b r)=0:=by
    by_cases nz:M.chartWord 0 y b r=0
    · simp [nonzeroStat,nz]
    · have t:=M.inside_classify hk hd ev br m six cap y b r nz
      dsimp only at t
      have d:height (M.chartWord 0 y b r).val≠3:=by split at t <;> omega
      simp [nonzeroStat,bitStat,heightCount,nz,d]
  simp only [e,Finset.sum_const_zero]

def insideFortyTwo:ℤ := M.sectionSum 0 (nonzeroStat (heightCount 4))

theorem inside_quadratic (S:OutsideChart M)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (cap:∀ x:C,wt x.val≤42) :
    M.sectionSum 0 (nonzeroStat (fun x=>(height x.val)^2))=71+8*M.insideFortyTwo ∧
    0≤M.insideFortyTwo ∧ M.insideFortyTwo≤4 := by
  obtain ⟨ms,mp⟩:=M.inside_cut_totals S hk hd ev hf hi br hr m six
  change M.sectionSum 0 (nonzeroStat (bitStat 0 (fun x=>height x.val)))=19 at ms
  change M.sectionSum 0 (nonzeroStat (bitStat 1 (fun x=>height x.val)))=20 at mp
  have os:=M.inside_root_odd hk hd ev br m six cap 0
  have op:=M.inside_root_odd hk hd ev br m six cap 1
  rw [if_pos rfl] at os
  rw [if_neg one_ne_zero] at op
  let m0:=nonzeroStat (bitStat 0 (fun x:C=>height x.val))
  let m1:=nonzeroStat (bitStat 1 (fun x:C=>height x.val))
  let o0:=nonzeroStat (bitStat 0 (oddHeight (C:=C)))
  let o1:=nonzeroStat (bitStat 1 (oddHeight (C:=C)))
  let n4:=nonzeroStat (heightCount (C:=C) 4)
  let sq:=nonzeroStat (fun x:C=>(height x.val)^2)
  have cost (y:Word 4) (b:F) (r:Word 2):
      let x:=M.chartWord 0 y b r
      sq x=2*m0 x+2*m1 x-o0 x-o1 x+8*n4 x ∧ 4*n4 x+o1 x≤m1 x ∧ 0≤n4 x := by
    dsimp only
    let x:=M.chartWord 0 y b r
    change sq x=2*m0 x+2*m1 x-o0 x-o1 x+8*n4 x ∧ 4*n4 x+o1 x≤m1 x ∧ 0≤n4 x
    by_cases nx:x=0
    · simp [m0,m1,o0,o1,n4,sq,nonzeroStat,nx]
    · have t:=M.inside_classify hk hd ev br m six cap y b r nx
      dsimp only at t
      have ar:∀ h:ℤ,∀ j:F,(h=0 ∨ h=1 ∨ h=2 ∨ (h=4 ∧ j=1))→
          let a:=if j=0 then h else 0
          let b:=if j=1 then h else 0
          let c:=if j=0 then h%2 else 0
          let d:=if j=1 then h%2 else 0
          let e:=if h=4 then (1:ℤ) else 0
          h^2=2*a+2*b-c-d+8*e ∧ 4*e+d≤b ∧ 0≤e:=by
        intro h j h'
        rcases h' with rfl|rfl|rfl|⟨rfl,rfl⟩ <;>
          first | decide | rcases Binary60.Low.bitCases j with rfl|rfl <;> decide
      have shape:height x.val=0 ∨ height x.val=1 ∨ height x.val=2 ∨ (height x.val=4 ∧ halfBit x.val=1):=by
        change (if y=0 then height x.val=1 else height x.val=0 ∨ height x.val=2 ∨ _) at t
        split at t
        · exact Or.inr (Or.inl t)
        · tauto
      simpa only [m0,m1,o0,o1,n4,sq,nonzeroStat,if_neg nx,bitStat,heightCount,oddHeight] using
        ar (height x.val) (halfBit x.val) shape
  have eq: M.sectionSum 0 sq = 2*M.sectionSum 0 m0+2*M.sectionSum 0 m1-
      M.sectionSum 0 o0-M.sectionSum 0 o1+8*M.insideFortyTwo := by
    change _=_-_-_+8*M.sectionSum 0 n4
    unfold sectionSum
    simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun y _=>Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun r _=>(cost y b r).1)))
  have bound:4*M.insideFortyTwo+M.sectionSum 0 o1≤M.sectionSum 0 m1:=by
    change 4*M.sectionSum 0 n4+_≤_
    unfold sectionSum
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun b _=>Finset.sum_le_sum (fun r _=>(cost y b r).2.1)))
  have lo:0≤M.insideFortyTwo:=by
    change 0≤M.sectionSum 0 n4
    unfold sectionSum
    exact Finset.sum_nonneg (fun y _=>Finset.sum_nonneg (fun b _=>Finset.sum_nonneg (fun r _=>(cost y b r).2.2)))
  change M.sectionSum 0 m0=19 at ms
  change M.sectionSum 0 m1=20 at mp
  change M.sectionSum 0 o0=3 at os
  change M.sectionSum 0 o1=4 at op
  change M.sectionSum 0 sq=_ ∧ _
  omega

end Binary57.Chart.OneProjection
