import Binary57.NineOneTParity
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary57.NineOneAggregate
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem section_sum_add {A:Type*} [AddCommMonoid A] (p:F) (f g:C→A):
    M.sectionSum p (fun x=>f x+g x)=M.sectionSum p f+M.sectionSum p g := by
  simp only [sectionSum,Finset.sum_add_distrib]

theorem section_sum_sub (p:F) (f g:C→ℤ):
    M.sectionSum p (fun x=>f x-g x)=M.sectionSum p f-M.sectionSum p g := by
  simp only [sectionSum,Finset.sum_sub_distrib]

theorem section_mul_left (p:F) (a:ℤ) (f:C→ℤ):
    M.sectionSum p (fun x=>a*f x)=a*M.sectionSum p f := by
  simp only [sectionSum,Finset.mul_sum]

theorem section_congr (p:F) (f g:C→ℤ)
    (e:∀ y b r,f (M.chartWord p y b r)=g (M.chartWord p y b r)):
    M.sectionSum p f=M.sectionSum p g :=
  Finset.sum_congr rfl (fun y _=>Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun r _=>e y b r)))

theorem inside_card (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (k:F):
    M.sectionSum 0 (nonzeroStat (bitStat k (fun _=>(1:ℤ))))=if k=0 then 63 else 64 := by
  unfold sectionSum
  have z (y:Word 4) (b:F) (r:Word 2):M.chartWord 0 y b r=0 ↔ y=0 ∧ b=0 ∧ r=0 := by
    constructor
    · intro s
      have n:M.wordChart (0,y,b,r)=M.wordChart (0,0,0,0):=s.trans M.chartWord_zero.symm
      simpa only [Prod.mk.injEq,true_and,eq_self] using M.wordChart.injective n
    · rintro ⟨rfl,rfl,rfl⟩; exact M.chartWord_zero
  simp only [nonzeroStat,bitStat,z,M.chart_q hk ev br]
  exact (by decide +kernel : ∀ k:F,
    (∑ y:Word 4,∑ b:F,∑ r:Word 2,
      if y=0 ∧ b=0 ∧ r=0 then 0 else if anis (bits2 b 0)+hyp4 y=k then (1:ℤ) else 0)=
    if k=0 then 63 else 64) k

def histFormula (i:Fin 9) (s n os on m0 m1 E:ℤ):ℤ :=
  ![2*n-on-m1+2*E,2*s-os-m0,2*on,2*os,m1-on-4*E,m0-os,0,0,2*E] i

theorem histFormula_point (h:Fin 5) (q:F)
    (shape:h.val=0 ∨ h.val=1 ∨ h.val=2 ∨ (h.val=4 ∧ q=1)) (i:Fin 9):
    2*(if 2*h.val+1-q.val=i.val then (1:ℤ) else 0)=
      histFormula i (if q=0 then 1 else 0) (if q=1 then 1 else 0)
        (if q=0 then (h.val%2:ℕ) else 0) (if q=1 then (h.val%2:ℕ) else 0)
        (if q=0 then h.val else 0) (if q=1 then h.val else 0) (if h.val=4 then 1 else 0) :=
  (by decide +kernel : ∀ h:Fin 5,∀ q:F,
    (h.val=0 ∨ h.val=1 ∨ h.val=2 ∨ (h.val=4 ∧ q=1))→∀ i:Fin 9,
    2*(if 2*h.val+1-q.val=i.val then (1:ℤ) else 0)=
      histFormula i (if q=0 then 1 else 0) (if q=1 then 1 else 0)
        (if q=0 then (h.val%2:ℕ) else 0) (if q=1 then (h.val%2:ℕ) else 0)
        (if q=0 then h.val else 0) (if q=1 then h.val else 0) (if h.val=4 then 1 else 0)) h q shape i

theorem inside_hist_full (S:OutsideChart M)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (cap:∀ x:C,wt x.val≤42) (i:Fin 9):
    M.sectionSum 0 (nonzeroStat (indexCount i.val))=
      ![52+M.insideFortyTwo,52,4,3,8-2*M.insideFortyTwo,8,0,0,M.insideFortyTwo] i := by
  obtain ⟨ms,mn⟩:=M.inside_cut_totals S hk hd ev hf hi br hr m six
  let s:=nonzeroStat (bitStat 0 (fun _:C=>(1:ℤ)))
  let n:=nonzeroStat (bitStat 1 (fun _:C=>(1:ℤ)))
  let os:=nonzeroStat (bitStat 0 (oddHeight (C:=C)))
  let on:=nonzeroStat (bitStat 1 (oddHeight (C:=C)))
  let v0:=nonzeroStat (bitStat 0 (fun x:C=>height x.val))
  let v1:=nonzeroStat (bitStat 1 (fun x:C=>height x.val))
  let E:=nonzeroStat (heightCount (C:=C) 4)
  have si:M.sectionSum 0 s=63:=M.inside_card hk ev br 0
  have ni:M.sectionSum 0 n=64:=M.inside_card hk ev br 1
  have osi:M.sectionSum 0 os=3:=M.inside_root_odd hk hd ev br m six cap 0
  have oni:M.sectionSum 0 on=4:=M.inside_root_odd hk hd ev br m six cap 1
  have e (y:Word 4) (b:F) (r:Word 2):
      let x:=M.chartWord 0 y b r
      2*nonzeroStat (indexCount i.val) x=histFormula i (s x) (n x) (os x) (on x) (v0 x) (v1 x) (E x) := by
    dsimp only
    let x:=M.chartWord 0 y b r
    change 2*nonzeroStat (indexCount i.val) x=histFormula i (s x) (n x) (os x) (on x) (v0 x) (v1 x) (E x)
    by_cases nx:x=0
    · simp only [s,n,os,on,v0,v1,E,nonzeroStat,nx,ite_true,mul_zero]
      fin_cases i <;> decide
    · have t:=M.inside_classify hk hd ev br m six cap y b r nx
      change (if y=0 then height x.val=1 else height x.val=0 ∨ height x.val=2 ∨
        (height x.val=4 ∧ halfBit x.val=1)) at t
      have H:height x.val=0 ∨ height x.val=1 ∨ height x.val=2 ∨
        (height x.val=4 ∧ halfBit x.val=1):=by split at t <;> tauto
      let u:Fin 5:=⟨(height x.val).toNat,by omega⟩
      have u' := Int.toNat_of_nonneg (height_nonneg_word hd ev x nx)
      have ueq:(u.val:ℤ)=height x.val:=u'
      have sh:u.val=0 ∨ u.val=1 ∨ u.val=2 ∨ (u.val=4 ∧ halfBit x.val=1):=by
        rw [←ueq] at H
        exact_mod_cast H
      have h:=histFormula_point u (halfBit x.val) sh i
      have ht:=t_split (ev x)
      have hp:= (tParity_height ev x).1
      unfold bitOdd at ht
      have X:(2*u.val+1-(halfBit x.val).val:ℕ)=i.val↔tval x.val=i.val:=by
        have Y: (halfBit x.val).val≤1:=Nat.le_of_lt_succ (halfBit x.val).val_lt
        omega
      simp only [X,Int.natCast_mod,Nat.cast_ofNat,ueq] at h
      simpa only [s,n,os,on,v0,v1,E,nonzeroStat,if_neg nx,bitStat,oddHeight,heightCount,indexCount,
        show u.val=4 ↔ height x.val=4 by omega] using h
  have eq:=M.section_congr 0 (fun x=>2*nonzeroStat (indexCount i.val) x)
    (fun x=>histFormula i (s x) (n x) (os x) (on x) (v0 x) (v1 x) (E x)) (fun y b r=>e y b r)
  rw [M.section_mul_left] at eq
  change M.sectionSum 0 v0=19 at ms
  change M.sectionSum 0 v1=20 at mn
  have Z:M.sectionSum 0 (fun _:C=>(0:ℤ))=0:=by simp only [sectionSum,Finset.sum_const_zero]
  have E':M.sectionSum 0 E=M.insideFortyTwo:=rfl
  fin_cases i
  · change 2*M.sectionSum 0 (nonzeroStat (indexCount 0))=M.sectionSum 0 (fun x=>2*n x-on x-v1 x+2*E x) at eq
    change M.sectionSum 0 (nonzeroStat (indexCount 0))=52+M.insideFortyTwo
    rw [M.section_sum_add 0 (fun x=>2*n x-on x-v1 x) (fun x=>2*E x),M.section_sum_sub 0 (fun x=>2*n x-on x) v1,M.section_sum_sub 0 (fun x=>2*n x) on,M.section_mul_left 0 2 n,M.section_mul_left 0 2 E,ni,oni,mn,E'] at eq
    omega
  · change 2*M.sectionSum 0 (nonzeroStat (indexCount 1))=M.sectionSum 0 (fun x=>2*s x-os x-v0 x) at eq
    change M.sectionSum 0 (nonzeroStat (indexCount 1))=52
    rw [M.section_sum_sub 0 (fun x=>2*s x-os x) v0,M.section_sum_sub 0 (fun x=>2*s x) os,M.section_mul_left 0 2 s,si,osi,ms] at eq
    omega
  · change 2*M.sectionSum 0 (nonzeroStat (indexCount 2))=M.sectionSum 0 (fun x=>2*on x) at eq
    change M.sectionSum 0 (nonzeroStat (indexCount 2))=4
    rw [M.section_mul_left 0 2 on,oni] at eq
    omega
  · change 2*M.sectionSum 0 (nonzeroStat (indexCount 3))=M.sectionSum 0 (fun x=>2*os x) at eq
    change M.sectionSum 0 (nonzeroStat (indexCount 3))=3
    rw [M.section_mul_left 0 2 os,osi] at eq
    omega
  · change 2*M.sectionSum 0 (nonzeroStat (indexCount 4))=M.sectionSum 0 (fun x=>v1 x-on x-4*E x) at eq
    change M.sectionSum 0 (nonzeroStat (indexCount 4))=8-2*M.insideFortyTwo
    rw [M.section_sum_sub 0 (fun x=>v1 x-on x) (fun x=>4*E x),M.section_sum_sub 0 v1 on,M.section_mul_left 0 4 E,mn,oni,E'] at eq
    omega
  · change 2*M.sectionSum 0 (nonzeroStat (indexCount 5))=M.sectionSum 0 (fun x=>v0 x-os x) at eq
    change M.sectionSum 0 (nonzeroStat (indexCount 5))=8
    rw [M.section_sum_sub 0 v0 os,ms,osi] at eq
    omega
  · change 2*M.sectionSum 0 (nonzeroStat (indexCount 6))=M.sectionSum 0 (fun x=>0) at eq
    change M.sectionSum 0 (nonzeroStat (indexCount 6))=0
    rw [Z] at eq
    omega
  · change 2*M.sectionSum 0 (nonzeroStat (indexCount 7))=M.sectionSum 0 (fun x=>0) at eq
    change M.sectionSum 0 (nonzeroStat (indexCount 7))=0
    rw [Z] at eq
    omega
  · change 2*M.sectionSum 0 (nonzeroStat (indexCount 8))=M.sectionSum 0 (fun x=>2*E x) at eq
    change M.sectionSum 0 (nonzeroStat (indexCount 8))=M.insideFortyTwo
    rw [M.section_mul_left 0 2 E,E'] at eq
    omega

end Binary57.Chart.OneProjection
