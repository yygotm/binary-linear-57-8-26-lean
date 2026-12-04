import Mathlib.Data.Int.Basic
import Mathlib.Tactic
namespace Binary57.NineOneModes
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

 

def kr2 (w:ℤ):ℤ:=((14-2*w)^2-14)/2
def kr3 (w:ℤ):ℤ:=((14-2*w)^3-40*(14-2*w))/6

structure Row where
  products:ℕ
  cubic:ℕ
  moment2:ℤ
  moment3:ℤ
  deriving DecidableEq, Repr

structure Count where
  row:Row
  ones:ℕ
  bothOdd:ℕ
  zeros:ℕ
  deriving DecidableEq, Repr

def empty : Count:=⟨⟨0,0,0,0⟩,0,0,0⟩

def addPair (outside:ℕ) (k x y:ℕ) (S:Count):Count:=
  let u:ℤ:=5+(k:ℤ)-outside
  let v:=u+1
  ⟨⟨S.row.products+(k/2)*x,S.row.cubic+k*(k-1)*x,
      S.row.moment2+y*kr2 u+x*kr2 v,S.row.moment3+y*kr3 u+x*kr3 v⟩,
    S.ones+x,S.bothOdd+(k%2)*x,S.zeros+y⟩

def finish (A:List ℕ) (b outside:ℕ) (S:Count):List Row :=
  let b11:=b-S.bothOdd
  let b01:=A[1]!-S.ones-2*b11
  let b00:=A[0]!-S.zeros-b01
  let w:ℤ:=5-(outside:ℤ)
  if S.bothOdd≤b ∧ S.ones+2*b11≤A[1]! ∧ S.zeros+b01≤A[0]! ∧ b00%2=0 then
    [⟨S.row.products,S.row.cubic,
      S.row.moment2+(b00/2:ℕ)*kr2 w+b01*kr2 (w+1)+b11*kr2 (w+2),
      S.row.moment3+(b00/2:ℕ)*kr3 w+b01*kr3 (w+1)+b11*kr3 (w+2)⟩]
  else []

 

def rowsFrom (A:List ℕ) (b outside cap:ℕ) (S:Count):ℕ→List Row
  | 0=>finish A b outside S
  | t+1=>
    let k:=t+2
    let upper:=min A[k]! (min ((32-S.row.products)/(k/2)) ((cap-S.row.cubic)/(k*(k-1))))
    (List.range (upper+1)).flatMap fun x=>
      let N:=addPair outside k x (A[k]!-x) S
      if N.bothOdd≤b ∧ N.row.products≤32 ∧ N.row.cubic≤cap ∧ N.ones≤A[1]! ∧ N.zeros≤A[0]! then
        rowsFrom A b outside cap N t
      else []

def rows (A:List ℕ) (b outside cap:ℕ):List Row := rowsFrom A b outside cap empty 7

def insideHist (e:ℕ):List ℕ:=[52+e,52,4,3,8-2*e,8,0,0,e-1]
def outsideHist (A:List ℕ):List ℕ :=
  A.zipWith (·-·) ([52+A[8]!,52,4,3,8-2*A[8]!,8,0,0,A[8]!]:List ℕ)
def cubes (A:List ℕ):ℕ := ((List.range 9).map fun j=>A[j]!*j^3).sum
def limit (A:List ℕ):ℕ:=8*((6117-cubes A)/24)-136

def passes (p q:Row) (cap:ℕ):Bool :=
  let s3:=364+p.moment3+q.moment3
  let a3:=364+p.moment3-q.moment3
  let a2:=91+p.moment2-q.moment2
  decide (p.cubic+q.cubic≤cap ∧ (cap-p.cubic-q.cubic)%32=0 ∧
    0≤s3 ∧ s3%128=0 ∧ 0≤a3 ∧ a3%128=0 ∧ 0≤a2 ∧ a2%128=0)

def byProducts (T:List Row) (j:ℕ):List Row := T.filter (fun p=>p.products==j)
def checked (A:List ℕ):Bool :=
  let cap:=limit A
  let I:=rows (insideHist A[8]!) 16 0 cap
  let O:=rows (outsideHist A) 8 1 cap
  (List.range 33).all (fun j=>
    let Y:=byProducts O (32-j)
    (byProducts I j).all (fun p=>Y.all (fun q=>!(passes p q cap))))

 
def spectra : List (List ℕ) := [
  [94,92,36,3,4,16,8,0,2],
  [98,86,28,15,10,10,4,0,4],
  [99,86,26,15,10,10,6,0,3],
  [98,84,31,19,3,8,9,0,3],
  [98,88,26,11,14,12,2,0,4],
  [99,84,27,19,9,8,5,0,4],
  [99,84,28,19,6,8,8,0,3],
  [99,88,24,11,14,12,4,0,3],
  [100,84,25,19,9,8,7,0,3],
  [100,84,26,19,6,8,10,0,2],
  [100,88,20,11,20,12,0,0,4],
  [101,84,23,19,9,8,9,0,2],
  [101,88,18,11,20,12,2,0,3],
  [102,88,16,11,20,12,4,0,2]]
end Binary57.NineOneModes
