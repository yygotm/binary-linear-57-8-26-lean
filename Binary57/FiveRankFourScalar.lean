import Binary57.ScalarSolve
namespace Binary57.FiveRankFour
open BinaryBasics CodeArithmetic ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def point (k:Nat):Word 6:=fun i=>if k.testBit i.val then 1 else 0
def q (p:Word 6):F:=p 0*p 1+p 2*p 3+p 4*p 5+p 4+p 5
def pair (p x:Word 6):F:=q (p+x)+q p+q x
def v (x:Word 6):ℤ:=if x=0 then 0 else
  (∑ k:Fin 5,((pair (point (#[1,2,4,8,15][k.val]!)) x).val:ℤ))-2+2*(q x).val
def feat (x:Word 6):Word 22:=fun i=>mono (termSet (coefficients6 i)) x
def zeros : Fin 17→Word 6 := fun i=>point (#[1,2,4,5,6,8,9,10,16,19,28,32,35,44,48,51,60][i.val]!)
def rows (i:Fin 17):Word 22:=feat (zeros i)
def pivots:Finset (Fin 22):={0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18}
def red (k:Fin 22):Word 17:=fun j=>if (#[18688,18689,18690,18692,18720,18432,16640,56067,18701,18785,55296,49920,18710,18850,0,0,93476,92160,83200,0,0,0][k.val]!:Nat).testBit j.val then 1 else 0
def free : Fin 5 ↪ Fin 22 := ⟨fun i=>#[14,15,19,20,21][i.val]!,by decide⟩
def coeff (c:Word 5) (a:Fin 22):F :=
  if a∈pivots then -(∑ j:Fin 5,(∑ i,red a i*rows i (free j))*c j) else
    ∑ j:Fin 5,if free j=a then c j else 0

theorem every_form (f:Word 6→F) (d:degreeLE 2 f) (zero:∀ x,x≠0→v x=0→f x=0) :
    ∃ c:Word 5,∀ x,f x=dot (feat x) (coeff c) := by
  obtain ⟨b,h⟩:=coefficient_vector6 f d
  change ∀ x,f x=dot (feat x) b at h
  have rows0 (i:Fin 17):dot (rows i) b=0:=by
    change dot (feat (zeros i)) b=0
    rw [←h]; exact zero _ ((by decide : ∀ i:Fin 17,zeros i≠0) i) ((by decide : ∀ i:Fin 17,v (zeros i)=0) i)
  obtain ⟨c,rep⟩:=solve rows pivots red (by decide +kernel) free (by decide) b rows0
  refine ⟨c,fun x=>?_⟩
  rw [h,show b=coeff c from funext rep]
end Binary57.FiveRankFour
