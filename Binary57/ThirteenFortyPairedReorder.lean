import Binary57.ThirteenFortyPairedLabels
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices FortyChart PairNormal
open LocalPrices.EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 3700000

def fourPick (j:Fin 4):Word 6:=![pt 13,pt 15,pt 21,pt 23] j

def pairedPerm (j:Fin 4) (x:Fin 8):Fin 8:=
  let a:=if j=0 ∨ j=2 then Equiv.swap (1:Fin 8) 2 x else x
  let b:=if j=2 ∨ j=3 then Equiv.swap (4:Fin 8) 5 a else a
  #[2,0,1,7,3,4,5,6][b]

noncomputable def pairedEquiv (j:Fin 4):Fin 8≃Fin 8:=
  Equiv.ofBijective (pairedPerm j)
    ⟨(by decide : ∀ j:Fin 4,Function.Injective (pairedPerm j)) j,
      Finite.surjective_of_injective ((by decide : ∀ j:Fin 4,Function.Injective (pairedPerm j)) j)⟩

def pairedUpdate (j:Fin 4) (x:Word 6):Word 6 :=
  takeBlock (fun p=>blockEmbed x (pairedPerm j p))

def pairedData (i:Fin 2):Data:=if i=0 then M2.data else M3.data

theorem pairedVerified (i:Fin 2):Verified (pairedData i) := by
  fin_cases i
  · exact M2.verified
  · exact M3.verified

def pairedCheck (i:Fin 2) (j:Fin 4):Prop :=
  (∀ x:Word 6,x≠0→numericHeight 2 (posTwo i (fourPick j)) (pairedUpdate j x)=(pairedData i).height x) ∧
  (∀ x:Word 6,(chartBit 2 (pairedUpdate j x)).val=(pairedData i).quad x)
instance (i:Fin 2) (j:Fin 4):Decidable (pairedCheck i j):=by unfold pairedCheck; infer_instance


end Binary57.EightOdd
