import Binary57.Fifteen36Data
import Binary57.ScalarSolve
namespace Binary57.LocalPrices.Seven5
open BinaryBasics CodeArithmetic ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000


def zeros (i:Fin 10):Word 5:=Fifteen36.pt5 (#[0,12,13,14,15,16,19,23,27,31][i.val]!:Nat)
def rows (i:Fin 10):Word 16:=features (zeros i)
def pivots:Finset (Fin 16):={0,1,2,3,4,5,6,7,9,13}
def red (k:Fin 16):Word 10:=fun i=>if (#[1,581,10,643,320,33,30,579,0,561,0,0,0,960,0,0][k.val]!:Nat).testBit i.val then 1 else 0
def free:Fin 6↪Fin 16:=⟨fun i=>#[8,10,11,12,14,15][i.val]!,by decide⟩
def matrix (a:Fin 16) (i:Fin 6):F:=if (#[0,54,6,37,37,0,0,55,1,56,2,4,8,0,16,32][a.val]!:Nat).testBit i.val then 1 else 0
def coefficient (c:Word 6):Word 16:=fun a=>∑ i:Fin 6,matrix a i*c i
def form (i:Fin 64):Nat:=#[0,408,1158,1310,2206,2310,3096,3456,4608,5016,5766,5918,6814,6918,7704,8064,17026,17178,17924,18332,18972,19332,20122,20226,20610,20762,21508,21916,22556,22916,23706,23810,33434,33538,34332,34692,35332,35740,36482,36634,37018,37122,37916,38276,38916,39324,40066,40218,49176,49536,50334,50438,51334,51486,52224,52632,53784,54144,54942,55046,55942,56094,56832,57240][i.val]!
open Fifteen36 (pt5)
def idx (c:Word 6):ℕ := ∑ i:Fin 6,(c i).val*2^i.val
private theorem pivots_ok:∀ a∈pivots,∀ j∈pivots,(∑ i,red a i*rows i j)=(if a=j then 1 else 0):=by decide +kernel
private theorem matrix_ok:∀ a:Fin 16,∀ j:Fin 6,matrix a j=
    (if a∈pivots then ∑ i,red a i*rows i (free j) else if free j=a then 1 else 0):=by decide +kernel
private theorem smallIndex:∀ c:Word 6,idx c<64:=by decide +kernel
private theorem indexed:∀ c:Word 6,∃ i:Fin 64,idx c=i.val ∧ coefficient c=mask16 (form i):=by
  have hc:∀ c:Word 6,coefficient c=mask16 (form ⟨idx c,smallIndex c⟩):=by decide +kernel
  intro c
  exact ⟨⟨idx c,smallIndex c⟩,rfl,hc c⟩

theorem complete (b:Word 16) (zero:∀ i,poly b (zeros i)=0) :
    ∃ i:Fin 64,b=mask16 (form i) := by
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
end Binary57.LocalPrices.Seven5
