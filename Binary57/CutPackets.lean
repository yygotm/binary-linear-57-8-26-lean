import Binary57.EdgeColorAll
namespace Binary57.EdgeColor
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
abbrev Point:=Fin 64
inductive Packet where
| one (a:Point)
| perp (points:List Point)
| fork (a b x y z:Point)
deriving Inhabited
def Packet.points:Packet→Finset Point
| .one a=>{a}
| .perp l=>l.toFinset
| .fork a b x y z=>{a,b,x,y,z}
def Packet.cost:Packet→ℕ
| .one _=>1 | .perp _=>2 | .fork ..=>4
def Packet.check:Packet→Bool
| .one _=>true
| .perp l=>l.all (fun a=>l.all (fun b=> !orthBit a b))
| .fork a b x y z=>decide (x≠y ∧ x≠z ∧ y≠z) && orthBit a b &&
    [x,y,z].all (fun u=> !orthBit u a && !orthBit u b)
def packetTable:Array (List Packet):=#[[],
[.fork 2 4 9 30 46,.fork 3 5 8 31 47,.one 62,.one 63],
[.fork 1 4 10 29 45,.fork 3 6 8 31 47,.one 61,.one 63],
[.fork 1 5 10 29 45,.fork 2 6 9 30 46,.one 61,.one 62],
[.fork 1 2 12 27 43,.fork 5 6 8 31 47,.one 59,.one 63],
[.fork 1 3 12 27 43,.fork 4 6 9 30 46,.one 59,.one 62],
[.fork 2 3 12 27 43,.fork 4 5 10 29 45,.one 59,.one 61],
[.perp [9,27,45,63],.perp [8,29,46,59],.perp [12,30,47,61],.perp [10,31,43,62]],
[.fork 1 2 12 23 39,.fork 4 31 9 10 55,.one 47,.one 63],
[.fork 1 3 12 23 39,.fork 5 30 8 10 55,.one 46,.one 62],
[.fork 2 3 12 23 39,.fork 6 29 8 9 55,.one 45,.one 61],
[.perp [5,23,45,63],.perp [4,29,46,55],.perp [12,30,47,61],.perp [6,31,39,62]],
[.fork 4 5 10 23 39,.fork 6 27 8 9 55,.one 43,.one 59],
[.perp [3,23,43,63],.perp [2,27,46,55],.perp [10,30,47,59],.perp [6,31,39,62]],
[.perp [3,23,43,63],.perp [5,31,39,61],.perp [9,29,47,59],.perp [1,27,45,55]],
[.perp [1,27,45,55],.perp [8,29,46,59],.perp [4,30,39,61],.perp [2,23,43,62]],
[.fork 32 55 43 45 46,.fork 39 47 59 61 62,.one 48,.one 63],
[.perp [3,4,32,39],.perp [5,8,48,61],.perp [9,31,45,59],.perp [2,30,43,55]],
[.perp [3,4,32,39],.perp [1,29,43,55],.perp [10,31,46,59],.perp [6,8,48,62]],
[.perp [5,10,32,47],.perp [2,9,48,59],.perp [1,29,43,55],.perp [6,30,39,63]],
[.perp [2,5,32,39],.perp [1,27,45,55],.perp [12,31,46,61],.perp [6,8,48,62]],
[.perp [3,12,32,47],.perp [4,9,48,61],.perp [1,27,45,55],.perp [6,30,39,63]],
[.perp [3,12,32,47],.perp [5,29,39,63],.perp [2,27,46,55],.perp [4,10,48,62]],
[.fork 8 9 27 29 32,.fork 10 12 30 31 48,.one 39,.one 55],
[.perp [2,9,32,43],.perp [1,23,45,59],.perp [12,31,46,61],.perp [4,10,48,62]],
[.perp [3,12,32,47],.perp [5,8,48,61],.perp [1,23,45,59],.perp [10,30,43,63]],
[.perp [3,12,32,47],.perp [9,29,43,63],.perp [2,23,46,59],.perp [6,8,48,62]],
[.fork 4 5 23 29 32,.fork 6 12 30 31 48,.one 43,.one 59],
[.perp [5,10,32,47],.perp [9,27,45,63],.perp [4,23,46,61],.perp [6,8,48,62]],
[.fork 2 3 23 27 32,.fork 6 10 30 31 48,.one 45,.one 61],
[.fork 1 3 23 27 32,.fork 5 9 29 31 48,.one 46,.one 62],
[.fork 1 2 23 27 32,.fork 4 8 29 30 48,.one 47,.one 63],
[.fork 16 55 27 29 30,.fork 23 31 59 61 62,.one 48,.one 63],
[.perp [3,4,16,23],.perp [5,8,48,61],.perp [9,29,47,59],.perp [2,27,46,55]],
[.perp [3,4,16,23],.perp [1,27,45,55],.perp [10,30,47,59],.perp [6,8,48,62]],
[.perp [5,10,16,31],.perp [2,9,48,59],.perp [1,27,45,55],.perp [6,23,46,63]],
[.perp [2,5,16,23],.perp [1,29,43,55],.perp [12,30,47,61],.perp [6,8,48,62]],
[.perp [3,12,16,31],.perp [4,9,48,61],.perp [1,29,43,55],.perp [6,23,46,63]],
[.perp [3,12,16,31],.perp [5,23,45,63],.perp [2,30,43,55],.perp [4,10,48,62]],
[.fork 8 9 16 43 45,.fork 10 12 46 47 48,.one 23,.one 55],
[.perp [2,9,16,27],.perp [1,29,39,59],.perp [12,30,47,61],.perp [4,10,48,62]],
[.perp [3,12,16,31],.perp [5,8,48,61],.perp [1,29,39,59],.perp [10,27,46,63]],
[.perp [3,12,16,31],.perp [9,27,45,63],.perp [2,30,39,59],.perp [6,8,48,62]],
[.fork 4 5 16 39 45,.fork 6 12 46 47 48,.one 27,.one 59],
[.perp [5,10,16,31],.perp [9,29,43,63],.perp [4,30,39,61],.perp [6,8,48,62]],
[.fork 2 3 16 39 43,.fork 6 10 46 47 48,.one 29,.one 61],
[.fork 1 3 16 39 43,.fork 5 9 45 47 48,.one 30,.one 62],
[.fork 1 2 16 39 43,.fork 4 8 45 46 48,.one 31,.one 63],
[.fork 16 39 27 29 30,.fork 23 31 43 45 46,.one 32,.one 47],
[.perp [3,4,32,39],.perp [5,8,16,29],.perp [9,27,45,63],.perp [2,23,43,62]],
[.perp [3,4,32,39],.perp [1,23,43,61],.perp [10,27,46,63],.perp [6,8,16,30]],
[.perp [5,10,32,47],.perp [2,9,16,27],.perp [1,23,43,61],.perp [6,31,39,62]],
[.perp [2,5,32,39],.perp [1,23,45,59],.perp [12,29,46,63],.perp [6,8,16,30]],
[.perp [3,12,32,47],.perp [4,9,16,29],.perp [1,23,45,59],.perp [6,31,39,62]],
[.perp [3,12,32,47],.perp [5,31,39,61],.perp [2,23,46,59],.perp [4,10,16,30]],
[.fork 8 9 16 32 59,.fork 12 23 61 62 63,.one 10,.one 39],
[.perp [2,9,32,43],.perp [1,27,45,55],.perp [12,29,46,63],.perp [4,10,16,30]],
[.perp [3,12,32,47],.perp [5,8,16,29],.perp [1,27,45,55],.perp [10,31,43,62]],
[.perp [3,12,32,47],.perp [9,31,43,61],.perp [2,27,46,55],.perp [6,8,16,30]],
[.fork 4 5 16 32 55,.fork 12 27 61 62 63,.one 6,.one 43],
[.perp [5,10,32,47],.perp [9,31,45,59],.perp [4,29,46,55],.perp [6,8,16,30]],
[.fork 2 3 16 32 55,.fork 10 29 59 62 63,.one 6,.one 45],
[.fork 1 3 16 32 55,.fork 9 30 59 61 63,.one 5,.one 46],
[.fork 1 2 16 32 55,.fork 8 31 59 61 62,.one 4,.one 47]]
def packs (h:Point):List Packet:=packetTable[h.val]!
def PacketRow (h:Point):Prop:=(∀ i:Point,eligible h i=true → ∃ p∈packs h,i∈p.points) ∧
    (∀ p∈packs h,p.check=true) ∧ ((packs h).map Packet.cost).sum≤10
instance (h:Point):Decidable (PacketRow h):=inferInstanceAs (Decidable (_ ∧ _))
theorem row_pilot:PacketRow 1:=by decide +kernel
end Binary57.EdgeColor
