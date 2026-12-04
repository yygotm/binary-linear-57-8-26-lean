import Mathlib.Data.Nat.Bitwise
namespace Binary57.Cost
 
def monomials (n degree : Nat) : List Nat :=
  ((List.range n).sublists.filter (fun indices => indices.length ≤ degree)).map
    (fun indices => (indices.map (fun i => 2^i)).sum)

def polar (q i j : Nat) : Bool :=
  q.testBit i ^^ q.testBit j ^^ q.testBit (i ^^^ j) ^^ q.testBit 0

def quartics (q : Nat) : List Nat :=
  (([1,2,4,8,16,32] : List Nat).sublists).filterMap fun t =>
    match t with
    | [a,b,c,d] =>
      if (polar q a b && polar q c d) ^^ (polar q a c && polar q b d) ^^
          (polar q a d && polar q b c) then some (a+b+c+d) else none
    | _ => none

def monomialAt (x m : Nat) : Bool := x &&& m == m

def layerValue (n q x : Nat) : Bool := q.testBit (x%64) ^^ (n==46 && x<64 && q.testBit 0)

def minClass (s parity j : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun u best => if u%2=parity ∧ u/2%2=j then min (u*(s-u)) best else best) 10000

def costs (n q x b : Nat) : Nat × Nat :=
  if x=0 then (10000,0) else
    let s := b-(52-n)/2
    let p := if layerValue n q x then 0 else 1
    (minClass s p 0 (List.range (s+1)),minClass s p 1 (List.range (s+1)))

 

def point (n q x b : Nat) (pf : List Nat) : Nat × Nat × Bool :=
  let (c₀,c₁) := costs n q x b
  let j := c₁<c₀
  (min c₀ c₁,max c₀ c₁-min c₀ c₁,decide j ^^ ((pf.filter (monomialAt x)).length%2==1))

abbrev PointPrice := Nat × Nat × Bool
abbrev Charge := Nat × List Nat

def prices (n q : Nat) (weights : Array Nat) : Array PointPrice :=
  let pf := quartics q
  ((List.range 128).map (fun x => point n q x weights[x]! pf)).toArray

def goodRow (ps : Array PointPrice) (e : Charge) : Bool :=
  let r := e.2
  r.all (·<128) && r.Nodup &&
    ((r.filter (fun x => ps[x]!.2.2)).length%2==1) &&
    (monomials 7 3).all (fun m => (r.filter (fun x => monomialAt x m)).length%2==0)

def charged (rows : List Charge) (x : Nat) :=
  ((rows.filter (fun a => a.2.contains x)).map Prod.fst).sum

def check (n q : Nat) (weights : Array Nat) (rows : List Charge) : Bool :=
  let ps := prices n q weights
  (n==46 || n==48) && weights.size==128 && rows.all (goodRow ps) &&
    (List.range 128).all (fun x => charged rows x≤ps[x]!.2.1) &&
    ((if n=48 then 31 else 50) < (ps.toList.map Prod.fst).sum + (rows.map Prod.fst).sum)

end Binary57.Cost
