import Binary57.BinaryScalarIndex
import Binary57.ScalarSolve
namespace Binary57.LocalPrices.Rank13
open BinaryBasics CodeArithmetic ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def zeros (i:Fin 11):Word 5:=fun j=>if (#[6,9,14,17,22,24,26,27,28,29,31][i.val]!:Nat).testBit j.val then 1 else 0
def rows (i:Fin 11):Word 16:=features (zeros i)
def pivots:Finset (Fin 16):={0,1,2,3,4,5,6,7,8,9,10}
def red (k:Fin 16):Word 11:=fun i=>if (#[52,1995,96,288,5,17,1813,1237,2040,2022,373,0,0,0,0,0][k.val]!:Nat).testBit i.val then 1 else 0
def free:Fin 5↪Fin 16:=⟨fun i=>#[11,12,13,14,15][i.val]!,by decide⟩
def matrix (a:Fin 16) (i:Fin 5):F:=if (#[31,31,3,12,5,10,16,16,5,10,16,1,2,4,8,16][a.val]!:Nat).testBit i.val then 1 else 0
def coefficient (c:Word 5):Word 16:=fun a=>∑ i:Fin 5,matrix a i*c i
def form (i:Fin 32):Nat:=#[0,2327,4647,6960,8475,10252,13116,14891,16939,19260,20492,22811,25392,27175,28951,30720,33987,36308,38628,40947,42456,44239,47103,48872,50920,53247,54479,56792,59379,61156,62932,64707][i.val]!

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
end Binary57.LocalPrices.Rank13
