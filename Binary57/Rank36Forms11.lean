import Binary57.BinaryScalarIndex
import Binary57.ScalarSolve
namespace Binary57.LocalPrices.Rank11
open BinaryBasics CodeArithmetic ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def zeros (i:Fin 11):Word 5:=fun j=>if (#[7,8,15,16,23,25,26,27,28,29,30][i.val]!:Nat).testBit j.val then 1 else 0
def rows (i:Fin 11):Word 16:=features (zeros i)
def pivots:Finset (Fin 16):={0,1,2,3,4,5,6,7,8,9,10}
def red (k:Fin 16):Word 11:=fun i=>if (#[2047,1995,1973,1781,2045,2039,1813,1237,2040,2022,693,0,0,0,0,0][k.val]!:Nat).testBit i.val then 1 else 0
def free:Fin 5↪Fin 16:=⟨fun i=>#[11,12,13,14,15][i.val]!,by decide⟩
def matrix (a:Fin 16) (i:Fin 5):F:=if (#[0,31,19,28,0,0,16,16,5,10,16,1,2,4,8,16][a.val]!:Nat).testBit i.val then 1 else 0
def coefficient (c:Word 5):Word 16:=fun a=>∑ i:Fin 5,matrix a i*c i
def form (i:Fin 32):Nat:=#[0,2310,4614,6912,8458,10252,13068,14858,16906,19212,20492,22794,25344,27142,28934,30720,33998,36296,38600,40910,42436,44226,47042,48836,50884,53186,54466,56772,59342,61128,62920,64718][i.val]!

private theorem pivots_ok:∀ a∈pivots,∀ j∈pivots,(∑ i,red a i*rows i j)=(if a=j then 1 else 0):=by decide +kernel
private theorem matrix_ok:∀ a:Fin 16,∀ j:Fin 5,matrix a j=
    (if a∈pivots then ∑ i,red a i*rows i (free j) else if free j=a then 1 else 0):=by decide +kernel
private theorem smallIndex:∀ c:Word 5,idx5 c<32:=by decide +kernel
private theorem indexed:∀ c:Word 5,∃ i:Fin 32,idx5 c=i.val ∧ coefficient c=mask16 (form i):=by
  have hc:∀ c:Word 5,coefficient c=mask16 (form ⟨idx5 c,smallIndex c⟩):=by decide +kernel
  intro c
  exact ⟨⟨idx5 c,smallIndex c⟩,rfl,hc c⟩

theorem complete (b:Word 16) (zero:∀ i,poly b (zeros i)=0) :
    ∃ i:Fin 32,b=mask16 (form i) := by
  obtain ⟨c,eq⟩:=solve rows pivots red pivots_ok free (by decide) b zero
  have e:b=coefficient c:=by
    funext a
    rw [eq a]
    simp only [coefficient,matrix_ok]
    by_cases t:a∈pivots
    · simp only [t,ite_true]; rw [(by decide : ∀ x:F,-x=x)]
    · simp only [t,ite_false,ite_mul,one_mul,zero_mul]
  obtain ⟨i,_,hc⟩:=indexed c
  exact ⟨i,e.trans hc⟩
end Binary57.LocalPrices.Rank11
