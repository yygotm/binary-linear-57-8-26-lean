import Binary57.RamseyEightModel
namespace Binary57.RamseyEight
open Std.Tactic.BVDecide.LRAT
def verts := List.finRange 8
def triangles : List Pattern := verts.flatMap fun a=> (verts.filter (a<·)).flatMap fun b=>
  ((verts.filter (b<·)).map fun c => .triangle a b c)
def quads : List Pattern := verts.flatMap fun a=> (verts.filter (a<·)).flatMap fun b=>
  (verts.filter (b<·)).flatMap fun c=>(verts.filter (c<·)).flatMap fun d=>
    [.square a b c d,.square a b d c,.square a c b d,.independent a b c d]
def rows := triangles ++ quads
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
theorem distinct_rows : ∀ r∈rows,r.vertices.Nodup := by
  have ok : rows.all (fun r=>decide r.vertices.Nodup)=true := by decide +kernel
  exact fun _ h=>of_decide_eq_true (List.all_eq_true.mp ok _ h)
end Binary57.RamseyEight
