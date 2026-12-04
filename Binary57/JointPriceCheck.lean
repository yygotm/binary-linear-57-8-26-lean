import Binary57.JointPriceSound
import Binary57.ScalarOptions
import Binary57.ScalarSeven
namespace Binary57.LocalPrices.JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

abbrev Group := Fin 3
abbrev Point := Fin 63
abbrev Quad := Fin 5 × Fin 5 × Fin 5 × Fin 5

structure Freq where
  group:Group
  squared:Bool
  phase:Fin 64
  slope:ℤ

structure Model where
  marks:ℕ
  size:Group→ℕ
  scalar:Group→Point→ScalarRow
  q:Point→Bool
  otherSingular:Point→Bool
  chosen:Option Point

structure Certificate where
  den:ℤ
  charge:ℤ
  terms:List Freq
  histogram:Point→ℕ→ℤ
  floor:Group→Point→ℤ
  ceiling:Point→ℤ

def ch (p:Fin 64) (x:Point):ℤ:=
  if ScalarSeven.parity (p.val &&& (x.val+1)) 6=0 then 1 else -1

def Freq.origin (M:Model) (p:Freq):ℤ:=
  let n:ℤ:=M.size p.group
  if p.squared then (n*n-n)/2 else n
def Freq.cap (M:Model) (p:Freq):ℤ:=
  if p.squared then (if p.phase=0 then 0 else 64*((M.size p.group:ℤ)/2)) else 64
def Freq.eval (M:Model) (p:Freq) (x:Point) (a:ℤ):ℤ :=
  ch p.phase x*(if p.squared then (a*a-(M.size p.group:ℤ))/2 else a)

def root (M:Model) (g:Group):ℤ:=(29-(M.marks:ℤ)-(M.size g:ℤ))/4

def Model.height (M:Model) (x:Point):ℕ:=(M.scalar 0 x).height
def Model.bound (M:Model):ℤ:=
  (match M.chosen with
  | none=>6117-24*11
  | some p=>5877-48*((M.height p:ℤ)-5))-(List.ofFn (fun g=> (2*root M g+1)^3)).sum
def Model.budget (M:Model):ℤ :=
  let total:ℤ:=(List.ofFn (fun x:Point=>(M.height x:ℤ)^2)).sum
  (List.ofFn (fun g:Group=>(4*total-64*(M.size g:ℤ)+(M.size g:ℤ)^2)/16)).sum

def Quad.parts (t:Quad):List ℕ:=[t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.val]
def Quad.first (t:Quad):ℕ:=t.1.val
def Quad.last (t:Quad):ℕ:=t.2.2.2.val
def Quad.sum (t:Quad):ℕ:=t.parts.sum
def Quad.groupMin (t:Quad) (j:Fin 3):ℕ:=
  let h:=t.first+t.parts[j.val+1]!
  min h (t.sum-h)

def cuts : List Quad :=
  (List.finRange 5).flatMap fun a=>(List.finRange 5).flatMap fun b=>
    (List.finRange 5).flatMap fun c=>(List.finRange 5).filterMap fun d=>
      if a≤b ∧ b≤c ∧ c≤d then some (a,b,c,d) else none

def admitsQuad (M:Model) (x:Point) (t:Quad):Bool :=
  let q:ℤ:=if M.q x then 1 else 0
  let a:=t.1.val
  let b:=t.2.1.val
  let c:=t.2.2.1.val
  let d:=t.2.2.2.val
  let v:=M.height x
  let d0:ℤ:=22+4*q+2*v
  let rootTop:ℤ:=if M.marks=13 then 1 else 0
  decide (t.sum=v ∧ (d=4→M.q x=true ∧ M.chosen.isSome=true) ∧
    (M.chosen=some x→d=4) ∧
    (M.q x=true ∧ v+(M.marks-1)/2≥9→a=0) ∧
    d0-9*(a:ℤ)≥rootTop*b ∧ d0-9*(b:ℤ)≥rootTop*a ∧
    d0-9*(c:ℤ)≥rootTop*a ∧ d0-9*(d:ℤ)≥rootTop*a)

def score (M:Model) (x:Point) (t:Quad):ℤ:=
  let q:ℤ:=if M.q x then 1 else 0
  let r:ℤ:=if M.otherSingular x then 3 else 0
  (t.parts.map fun h=>let s:=2*(h:ℤ)+1-q; s^3+r*s*(s-1)).sum

def histCost (C:Certificate) (x:Point) (t:Quad):ℤ:=
  (List.ofFn (fun g:Group=>C.histogram x (t.groupMin g))).sum

def floorAt (M:Model) (C:Certificate) (g:Group) (x:Point) (j:ℕ):ℤ:=
  let r:=M.scalar g x
  let a:=r.signal j
  C.den*r.cost j+C.histogram x (min j (r.height-j))+
    (C.terms.map fun p=>if p.group=g then p.slope*p.eval M x a else 0).sum

def total (M:Model) (C:Certificate):ℤ:=
  -C.charge*M.bound+(C.terms.map fun p=>p.origin M*p.slope-p.cap M*max p.slope 0).sum+
    (List.ofFn (fun g:Group=>(List.ofFn (C.floor g)).sum)).sum-
    (List.ofFn C.ceiling).sum

def check (M:Model) (C:Certificate):Bool :=
  decide (0<C.den ∧ 0≤C.charge) &&
  (List.finRange 63).all (fun x=>
    cuts.all (fun t=>if admitsQuad M x t then decide (histCost C x t-C.charge*score M x t≤C.ceiling x) else true) &&
    (List.finRange 3).all (fun g=>
      let r:=M.scalar g x
      decide (r.height≤8) &&
      (List.finRange 9).all (fun j=>if r.admits j.val then decide (C.floor g x≤floorAt M C g x j.val) else true))) &&
  decide (C.den*M.budget<total M C)

theorem cut_mem (t:Quad) (a:t.1≤t.2.1) (b:t.2.1≤t.2.2.1) (c:t.2.2.1≤t.2.2.2):
    t∈cuts := by
  unfold cuts
  apply List.mem_flatMap.mpr
  refine ⟨t.1,List.mem_finRange _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨t.2.1,List.mem_finRange _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨t.2.2.1,List.mem_finRange _,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨t.2.2.2,List.mem_finRange _,?_⟩
  rw [if_pos ⟨a,b,c⟩]

theorem accepted_rows (M:Model) (C:Certificate) (ok:check M C=true):
    (0<C.den ∧ 0≤C.charge) ∧
    (∀ x:Point,∀ t∈cuts,admitsQuad M x t=true→histCost C x t-C.charge*score M x t≤C.ceiling x) ∧
    (∀ g:Group,∀ x:Point,∀ j:ℕ,(M.scalar g x).admits j→C.floor g x≤floorAt M C g x j) ∧
    C.den*M.budget<total M C := by
  unfold check at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies] at ok
  refine ⟨ok.1.1,fun x t mt h=>?_,fun g x j jh=>?_,ok.2⟩
  · have e:=(ok.1.2 x).1 t mt
    rw [if_pos h] at e
    exact of_decide_eq_true e
  · have b:=(ok.1.2 x).2 g
    have bound:(M.scalar g x).height≤8:=b.1
    have e:=b.2 ⟨j,by have h:=jh.1; omega⟩
    rw [if_pos jh] at e
    exact of_decide_eq_true e

end Binary57.LocalPrices.JointCheck
