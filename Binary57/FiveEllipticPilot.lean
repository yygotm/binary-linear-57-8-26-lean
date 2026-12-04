import Binary57.FiveLineCap
namespace Binary57.Chart.HyperScores
open Binary58 BinaryBasics CodeArithmetic
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
def cubicTerm (q:F) (i:Fin 5):ℤ:=c3 q (time q i.val) i.val
def squareTerm (q:F) (i:Fin 5):ℤ:=c2 q (time q i.val) i.val
def fibreTest (q:F) (a:Fin 5):Prop:=∀ b c d:Fin 5,
  let v:=a.val+b.val+c.val+d.val
  (v=0 ∨ v=2 ∨ (q=1 ∧ v=4)) → a.val%2=b.val%2 → a.val%2=c.val%2 → a.val%2=d.val%2 →
  cubicTerm q a+cubicTerm q b+cubicTerm q c+cubicTerm q d=(if a.val%2=1 then 96 else 0) ∧
  (time q a.val≠8 → time q b.val≠8 → time q c.val≠8 → time q d.val≠8 →
   squareTerm q a+squareTerm q b+squareTerm q c+squareTerm q d≤0)
theorem ellipse_five_pilot:fibreTest 1 0:=by unfold fibreTest; decide +kernel
end Binary57.Chart.HyperScores
