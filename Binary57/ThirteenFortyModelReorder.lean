import Binary57.ThirteenFortyMass
import Binary57.ThirteenPositiveFirst
import Binary57.ThirteenFortyModel0Verified
import Binary57.ThirteenFortyModel1Verified
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices
open LocalPrices.EvenAux FortyChart
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

def takeBlock (x:Word 8):Word 6:=![x 0,x 1,x 3,x 4,x 5,x 6]
theorem takeBlock_left (x:Word 6):takeBlock (blockEmbed x)=x:=
  (by decide +kernel : ∀ x:Word 6,takeBlock (blockEmbed x)=x) x

def perm01 (m:Fin 5) (i:Fin 8):Fin 8 :=
  if m=0 then #[0,1,2,7,3,4,5,6][i] else #[2,0,1,3,4,5,6,7][i]

noncomputable def equ01 (m:Fin 5):Fin 8≃Fin 8:=
  Equiv.ofBijective (perm01 m)
    ⟨(by decide : ∀ m:Fin 5,Function.Injective (perm01 m)) m,
      Finite.surjective_of_injective ((by decide : ∀ m:Fin 5,Function.Injective (perm01 m)) m)⟩

def update01 (m:Fin 5) (x:Word 6):Word 6 :=
  takeBlock (fun i=>blockEmbed x (perm01 m i))


end Binary57.EightOdd
