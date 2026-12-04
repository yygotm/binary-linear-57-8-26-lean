import Binary57.Fifteen36Data
import Binary57.ScalarSolve
namespace Binary57.LocalPrices.Seven4
open BinaryBasics CodeArithmetic ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000


def zeros (i:Fin 12):Word 5:=Fifteen36.pt5 (#[0,1,2,4,7,8,9,14,19,20,22,31][i.val]!:Nat)
def rows (i:Fin 12):Word 16:=features (zeros i)
def pivots:Finset (Fin 16):={0,1,2,3,4,5,6,7,8,9,10,11}
def red (k:Fin 16):Word 12:=fun i=>if (#[1,3,5,9,33,520,4092,2535,99,3315,1541,1705,0,0,0,0][k.val]!:Nat).testBit i.val then 1 else 0
def free:Fin 4↪Fin 16:=⟨fun i=>#[12,13,14,15][i.val]!,by decide⟩
def matrix (a:Fin 16) (i:Fin 4):F:=if (#[0,0,0,0,0,4,13,12,0,8,1,3,1,2,4,8][a.val]!:Nat).testBit i.val then 1 else 0
def coefficient (c:Word 4):Word 16:=fun a=>∑ i:Fin 4,matrix a i*c i
def form (i:Fin 16):Nat:=#[0,7232,10240,13376,16608,23712,26848,29856,33472,40576,43712,46720,49696,56928,59936,63072][i.val]!
open Fifteen36 (pt5)
def idx (c:Word 4):ℕ := ∑ i:Fin 4,(c i).val*2^i.val
private theorem pivots_ok:∀ a∈pivots,∀ j∈pivots,(∑ i,red a i*rows i j)=(if a=j then 1 else 0):=by decide +kernel
private theorem matrix_ok:∀ a:Fin 16,∀ j:Fin 4,matrix a j=
    (if a∈pivots then ∑ i,red a i*rows i (free j) else if free j=a then 1 else 0):=by decide +kernel
private theorem smallIndex:∀ c:Word 4,idx c<16:=by decide +kernel
private theorem indexed:∀ c:Word 4,∃ i:Fin 16,idx c=i.val ∧ coefficient c=mask16 (form i):=by
  have hc:∀ c:Word 4,coefficient c=mask16 (form ⟨idx c,smallIndex c⟩):=by decide +kernel
  intro c
  exact ⟨⟨idx c,smallIndex c⟩,rfl,hc c⟩

theorem complete (b:Word 16) (zero:∀ i,poly b (zeros i)=0) :
    ∃ i:Fin 16,b=mask16 (form i) := by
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
end Binary57.LocalPrices.Seven4
