import Binary57.NineOneModes
import Mathlib.Data.List.Sort
namespace Binary57.NineOneAggregate
open scoped Classical
set_option maxRecDepth 8192

 
structure Totals where
  singOdd:ℕ
  otherOdd:ℕ
  otherThree:ℕ
  singThree:ℕ
  fours:ℕ
  square:ℕ
  gap4:ℕ
  deriving DecidableEq, Ord, Repr

instance : BEq Totals := ⟨fun a b=>decide (a=b)⟩
instance : LawfulBEq Totals where
  eq_of_beq h:=of_decide_eq_true h
  rfl:=decide_eq_true rfl

def empty:Totals:=⟨0,0,0,0,0,0,0⟩

def plus (a b:Totals):Totals:=
  ⟨a.singOdd+b.singOdd,a.otherOdd+b.otherOdd,a.otherThree+b.otherThree,a.singThree+b.singThree,
   a.fours+b.fours,a.square+b.square,a.gap4+b.gap4⟩

structure Row where
  q:ℕ
  v:ℕ
  odd: List ℕ
  mags: List ℕ
  evenRank:Bool
  deriving DecidableEq, Ord, Repr

instance : BEq Row := ⟨fun a b=>decide (a=b)⟩
instance : LawfulBEq Row where
  eq_of_beq h:=of_decide_eq_true h
  rfl:=decide_eq_true rfl

 

def part4 (q v a:ℕ):List (List ℕ):=
  let cap:ℤ:=(20+(4*q:ℕ)+(2*a:ℕ)-(v:ℤ))/8
  (List.range (cap.toNat+1)).flatMap fun i=>
    (List.range (cap.toNat+1)).flatMap fun j=>
    (List.range (cap.toNat+1)).flatMap fun k=>
      let l:=a-i-j-k
      if i≤j ∧ j≤k ∧ k≤l ∧ l≤cap.toNat ∧ i+j+k+l=a then [[i,j,k,l]] else []

def oddCount (xs:List ℕ):ℕ := (xs.map (·%2)).sum
def count3 (xs:List ℕ):ℕ := (xs.filter (·==3)).length
def count4 (xs:List ℕ):ℕ := (xs.filter (·==4)).length
def square (xs:List ℕ):ℕ := (xs.map fun x=>x*x).sum

def rowTotals (r:Row) (gap:ℕ) (hs:List ℕ):Totals :=
  let o:=oddCount hs
  ⟨o*(1-r.q),o*r.q,count3 hs*r.q,count3 hs*(1-r.q),count4 hs,square hs,
    if gap=4 then 1 else 0⟩

def options (r:Row):List Totals :=
  (r.mags.flatMap fun d=>
    if d≤r.v ∧ (r.v-d)%2=0 then
      let a:=(r.v+d)/2
      let b:=(r.v-d)/2
      (part4 r.q r.v a).flatMap fun i=>
        (part4 r.q r.v b).filterMap fun j=>
          let hs:=i++j
          let n:=oddCount hs
          if n∈r.odd ∧ (r.evenRank=true→n%4=0) then some (rowTotals r d hs) else none
    else []).eraseDups

def insertRow (r:Row):List Row→List Row
  | []=>[r]
  | x::xs=>if compare r x = .gt then x::insertRow r xs else r::x::xs

def sortRows : List Row→List Row
  | []=>[]
  | x::xs=>insertRow x (sortRows xs)

def dedup (xs:List Totals):List Totals := xs.eraseDups
def appendRows (L:List Totals) (r:Row):List Totals :=
  let O:=options r
  dedup (L.flatMap fun a=>O.map (plus a))
def states (rows:List Row):List Totals := rows.foldl appendRows [empty]

def evalDot (x y:ℕ):ℕ :=
  ((x &&& y)%2+((x &&& y)/2)%2+((x &&& y)/4)%2+((x &&& y)/8)%2)%2

def affine (i w:ℕ):ℕ:=(i/16+evalDot i w)%2

 
def hyp (w:ℕ):ℕ:=( (if w%4=0 then 0 else 1)+(if w/4=0 then 0 else 1))%2
def polar (a b:ℕ):ℕ:=(hyp a+hyp b+hyp (a ^^^ b))%2
def pairDiff (j:Fin 2):ℕ×ℕ:=if j=0 then (3,2) else (3,7)

def q (w:ℕ):ℕ:=1-hyp w
def mass (t:Fin 2) (w:ℕ):ℕ :=
  let (a,b):=pairDiff t
  4*q w+2*((polar a w+hyp a)%2+(polar b w+hyp b)%2)

def coord : List ℕ:=List.range 16
def aff : List ℕ:=List.range 32

def profileRow (t:Fin 2) (alpha d:ℕ) (rankZero:Bool) (f:ℕ→List ℕ) (w:ℕ):Row :=
  let v:=mass t w
  let mags:=if (v/2+alpha)%2=1 then [2] else if d=1 then [0,4] else [0]
  ⟨q w,v,f w,mags,rankZero⟩

def addProfile (t:Fin 2) (alpha d:ℕ) (rankZero:Bool) (f:ℕ→List ℕ) :
    Bool × ℕ × List Row :=
  (rankZero=false && alpha==0 && coord.all (fun w=>f w==[2,6]),d,
    sortRows (coord.map (profileRow t alpha d rankZero f)))

section
attribute [local irreducible] sortRows coord

theorem addProfile_rows (t:Fin 2) (alpha d:ℕ) (rankZero:Bool) (f:ℕ→List ℕ) :
    (addProfile t alpha d rankZero f).2.2=sortRows (coord.map (profileRow t alpha d rankZero f)) := by
  unfold addProfile
  rfl
end

def lowPoints (t:Fin 2):List ℕ:=coord.filter (fun w=>mass t w<4)
def linearOptions (t:Fin 2):List ℕ:=aff.filter (fun i=>(lowPoints t).all (fun w=>affine i w==0))
def quadraticOptions (t:Fin 2):List ℕ:=aff.filter (fun i=>(lowPoints t).all (fun w=>affine i w==hyp w))

def feasible (r:Bool × ℕ × List Row):Bool :=
  r.2.2.all (fun x=>x.mags.any (fun a=>decide (a≤x.v)))

def typesZero (t:Fin 2):List (Bool × ℕ × List Row) :=
  (linearOptions t).flatMap fun i=>(linearOptions t).flatMap fun j=>(quadraticOptions t).flatMap fun k=>
    [1,2].map fun d=>addProfile t 0 d true
      (fun w=>if affine i w=1 ∨ affine j w=1 ∨ affine k w≠hyp w then [4] else [0,8])

def typesTwo (t:Fin 2):List (Bool × ℕ × List Row) :=
  if coord.any (fun w=>mass t w==0) then [] else
    [0,1].flatMap fun alpha=>aff.flatMap fun k=>
      let coeff (w:ℕ):ℕ:=(alpha*hyp w+affine k w)%2
      if (lowPoints t).all (fun w=>coeff w==0) then
        [1,2].map (fun d=>addProfile t alpha d false (fun w=>if coeff w=1 then [4] else [2,6]))
      else []

def types (t:Fin 2):List (Bool × ℕ × List Row) :=
  ((typesZero t ++ typesTwo t).filter feasible).eraseDups

def distribution (period:Bool) (d E:ℕ) (x:Totals):Option (List ℕ) := do
  let h:ℤ:=3+x.singOdd
  let g:ℤ:=4+x.otherOdd
  let b:ℤ:=x.otherThree
  let d40:ℤ:=x.singThree
  if period=true ∧ h+g+1>32 then none else
  if x.gap4 ≠ (if d=1 then 2 else 0) ∨ x.fours≠0 ∨ x.square+71+8*E≠223 then none else
  if (35-h-2*d40)%2≠0 ∨ (76-g-2*b-4*E)%2≠0 then none else
  let A3:=h-d40
  let A5:=(35-h-2*d40)/2
  let A7:=d40
  let A1:=111-A3-A5-A7
  let A2:=g-b
  let A6:=b
  let A8:ℤ:=E
  let A4:=(76-g-2*b-4*E)/2
  let A0:=144-A2-A6-A8-A4
  let A:List ℤ:=[A0,A1,A2,A3,A4,A5,A6,A7,A8]
  let n:ℤ:=6117-(((List.range 9).map fun i:ℕ=>(A[i]!:ℤ)*((i:ℤ)^3)).sum)
  if A.any (fun x=>decide (x<0)) ∨ n%24≠0 ∨ n/24<11 ∨ (E>0 ∧ n/24<25) then
    none
  else some (A.map Int.toNat)

def spectra (t:Fin 2):List (List ℕ) :=
  ((types t).flatMap fun (period,d,rows)=>
    (states rows).flatMap fun x=>(List.range 5).filterMap (fun e=>distribution period d e x)).eraseDups

end Binary57.NineOneAggregate
