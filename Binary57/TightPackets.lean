import Binary57.CutPackets
namespace Binary57.EdgeColor
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
def tightCost:Packet→Nat
| .one _=>1 | .perp _=>2 | .fork ..=>3
def tightCheck (p:Packet):Bool:=match p with
| .fork a b x y z=>decide (x≠y ∧ z=y) && orthBit a b && [x,y].all (fun u=> !orthBit u a && !orthBit u b)
| q=>q.check
def tightTable:Array (List Packet):=#[[],
[.fork 2 4 9 30 30,.fork 3 5 47 63 63,.fork 8 31 46 62 62],
[.fork 1 4 10 29 29,.fork 3 6 47 63 63,.fork 8 31 45 61 61],
[.fork 1 5 10 29 29,.fork 2 6 46 62 62,.fork 9 30 45 61 61],
[.fork 1 2 12 27 27,.fork 5 6 47 63 63,.fork 8 31 43 59 59],
[.fork 1 3 12 27 27,.fork 4 6 46 62 62,.fork 9 30 43 59 59],
[.fork 2 3 12 27 27,.fork 4 5 45 61 61,.fork 10 29 43 59 59],
[.perp [9,27,45,63],.perp [8,29,46,59],.perp [12,30,47,61],.perp [10,31,43,62]],
[.fork 1 2 12 23 23,.fork 4 31 39 55 55,.fork 9 10 47 63 63],
[.fork 1 3 12 23 23,.fork 5 30 39 55 55,.fork 8 10 46 62 62],
[.fork 2 3 12 23 23,.fork 6 29 39 55 55,.fork 8 9 45 61 61],
[.perp [5,23,45,63],.perp [4,29,46,55],.perp [12,30,47,61],.perp [6,31,39,62]],
[.fork 4 5 10 23 23,.fork 6 27 39 55 55,.fork 8 9 43 59 59],
[.perp [3,23,43,63],.perp [2,27,46,55],.perp [10,30,47,59],.perp [6,31,39,62]],
[.perp [3,23,43,63],.perp [5,31,39,61],.perp [9,29,47,59],.perp [1,27,45,55]],
[.perp [1,27,45,55],.perp [8,29,46,59],.perp [4,30,39,61],.perp [2,23,43,62]],
[.fork 32 55 43 45 45,.fork 39 46 59 63 63,.fork 47 48 61 62 62],
[.perp [3,4,32,39],.perp [5,8,48,61],.perp [9,31,45,59],.perp [2,30,43,55]],
[.perp [3,4,32,39],.perp [1,29,43,55],.perp [10,31,46,59],.perp [6,8,48,62]],
[.perp [5,10,32,47],.perp [2,9,48,59],.perp [1,29,43,55],.perp [6,30,39,63]],
[.perp [2,5,32,39],.perp [1,27,45,55],.perp [12,31,46,61],.perp [6,8,48,62]],
[.perp [3,12,32,47],.perp [4,9,48,61],.perp [1,27,45,55],.perp [6,30,39,63]],
[.perp [3,12,32,47],.perp [5,29,39,63],.perp [2,27,46,55],.perp [4,10,48,62]],
[.fork 8 9 27 29 29,.fork 10 12 32 48 48,.fork 30 31 39 55 55],
[.perp [2,9,32,43],.perp [1,23,45,59],.perp [12,31,46,61],.perp [4,10,48,62]],
[.perp [3,12,32,47],.perp [5,8,48,61],.perp [1,23,45,59],.perp [10,30,43,63]],
[.perp [3,12,32,47],.perp [9,29,43,63],.perp [2,23,46,59],.perp [6,8,48,62]],
[.fork 4 5 23 29 29,.fork 6 12 32 48 48,.fork 30 31 43 59 59],
[.perp [5,10,32,47],.perp [9,27,45,63],.perp [4,23,46,61],.perp [6,8,48,62]],
[.fork 2 3 23 27 27,.fork 6 10 32 48 48,.fork 30 31 45 61 61],
[.fork 1 3 23 27 27,.fork 5 9 32 48 48,.fork 29 31 46 62 62],
[.fork 1 2 23 27 27,.fork 4 8 32 48 48,.fork 29 30 47 63 63],
[.fork 16 55 27 29 29,.fork 23 30 59 63 63,.fork 31 48 61 62 62],
[.perp [3,4,16,23],.perp [5,8,48,61],.perp [9,29,47,59],.perp [2,27,46,55]],
[.perp [3,4,16,23],.perp [1,27,45,55],.perp [10,30,47,59],.perp [6,8,48,62]],
[.perp [5,10,16,31],.perp [2,9,48,59],.perp [1,27,45,55],.perp [6,23,46,63]],
[.perp [2,5,16,23],.perp [1,29,43,55],.perp [12,30,47,61],.perp [6,8,48,62]],
[.perp [3,12,16,31],.perp [4,9,48,61],.perp [1,29,43,55],.perp [6,23,46,63]],
[.perp [3,12,16,31],.perp [5,23,45,63],.perp [2,30,43,55],.perp [4,10,48,62]],
[.fork 8 9 16 43 43,.fork 10 12 46 48 48,.fork 23 55 45 47 47],
[.perp [2,9,16,27],.perp [1,29,39,59],.perp [12,30,47,61],.perp [4,10,48,62]],
[.perp [3,12,16,31],.perp [5,8,48,61],.perp [1,29,39,59],.perp [10,27,46,63]],
[.perp [3,12,16,31],.perp [9,27,45,63],.perp [2,30,39,59],.perp [6,8,48,62]],
[.fork 4 5 16 39 39,.fork 6 12 46 48 48,.fork 27 59 45 47 47],
[.perp [5,10,16,31],.perp [9,29,43,63],.perp [4,30,39,61],.perp [6,8,48,62]],
[.fork 2 3 16 39 39,.fork 6 10 46 48 48,.fork 29 61 43 47 47],
[.fork 1 3 16 39 39,.fork 5 9 45 48 48,.fork 30 62 43 47 47],
[.fork 1 2 16 39 39,.fork 4 8 45 48 48,.fork 31 63 43 46 46],
[.fork 16 39 27 29 29,.fork 23 30 43 47 47,.fork 31 32 45 46 46],
[.perp [3,4,32,39],.perp [5,8,16,29],.perp [9,27,45,63],.perp [2,23,43,62]],
[.perp [3,4,32,39],.perp [1,23,43,61],.perp [10,27,46,63],.perp [6,8,16,30]],
[.perp [5,10,32,47],.perp [2,9,16,27],.perp [1,23,43,61],.perp [6,31,39,62]],
[.perp [2,5,32,39],.perp [1,23,45,59],.perp [12,29,46,63],.perp [6,8,16,30]],
[.perp [3,12,32,47],.perp [4,9,16,29],.perp [1,23,45,59],.perp [6,31,39,62]],
[.perp [3,12,32,47],.perp [5,31,39,61],.perp [2,23,46,59],.perp [4,10,16,30]],
[.fork 8 9 16 32 32,.fork 10 12 62 63 63,.fork 23 39 59 61 61],
[.perp [2,9,32,43],.perp [1,27,45,55],.perp [12,29,46,63],.perp [4,10,16,30]],
[.perp [3,12,32,47],.perp [5,8,16,29],.perp [1,27,45,55],.perp [10,31,43,62]],
[.perp [3,12,32,47],.perp [9,31,43,61],.perp [2,27,46,55],.perp [6,8,16,30]],
[.fork 4 5 16 32 32,.fork 6 12 62 63 63,.fork 27 43 55 61 61],
[.perp [5,10,32,47],.perp [9,31,45,59],.perp [4,29,46,55],.perp [6,8,16,30]],
[.fork 2 3 16 32 32,.fork 6 10 62 63 63,.fork 29 45 55 59 59],
[.fork 1 3 16 32 32,.fork 5 9 61 63 63,.fork 30 46 55 59 59],
[.fork 1 2 16 32 32,.fork 4 8 61 62 62,.fork 31 47 55 59 59]]
def tights (h:Point):List Packet:=tightTable[h.val]!
def TightRow (h:Point):Prop:=(∀ i:Point,eligible h i=true → ∃ p∈tights h,i∈p.points) ∧
    (∀ p∈tights h,tightCheck p=true) ∧ ((tights h).map tightCost).sum≤9
instance (h:Point):Decidable (TightRow h):=inferInstanceAs (Decidable (_ ∧ _))
theorem tight_pilot:TightRow 1:=by decide +kernel
end Binary57.EdgeColor
