import Binary57.ChargeSound
import Binary57.Certify0
import Binary57.Certify1
import Binary57.Certify2
import Binary57.Certify3
import Binary57.Certify4
import Binary57.Certify5
import Binary57.Certify6
import Binary57.Certify7
import Binary57.Certify8
namespace Binary57.Cost
open BinaryBasics CodeArithmetic
open scoped BigOperators

def heavyN (i : Fin 9) := if i.val<6 then 48 else 46
def modelWeights : Fin 9 → Array Nat := ![weightsG0,weightsG1,weightsG2,weightsG3,weightsG4,weightsG5,weightsG6,weightsG7,weightsG8]

theorem all_certified (i : Fin 9) {q : Nat} (quad : QuadraticMask q)
    (forced : ∀ x<64,mandated (heavyN i) x (modelWeights i)=true → q.testBit x=wantedBit (heavyN i) x)
    (budget : viable (heavyN i) q (modelWeights i)=true) :
    ∃ rows,check (heavyN i) q (modelWeights i) rows=true := by
  fin_cases i
  · exact certified0 quad forced budget
  · exact certified1 quad forced budget
  · exact certified2 quad forced budget
  · exact certified3 quad forced budget
  · exact certified4 quad forced budget
  · exact certified5 quad forced budget
  · exact certified6 quad forced budget
  · exact certified7 quad forced budget
  · exact certified8 quad forced budget

 

theorem nine_model_obstruction (i : Fin 9) {q : Nat} (quad : QuadraticMask q)
    (forced : ∀ x<64,mandated (heavyN i) x (modelWeights i)=true → q.testBit x=wantedBit (heavyN i) x)
    (budget : viable (heavyN i) q (modelWeights i)=true) (g : Word 7 → F) (degree : degreeLE 3 g)
    (j : Fin 128 → Bool)
    (sectionBit : ∀ x : Fin 128,g (unpack x.val)=fieldBit ((j x) ^^ (((quartics q).filter (monomialAt x.val)).length%2==1))) :
    (if heavyN i=48 then 31 else 50)<∑ x : Fin 128,if j x
      then (costs (heavyN i) q x (modelWeights i)[x.val]!).2 else (costs (heavyN i) q x (modelWeights i)[x.val]!).1 := by
  obtain ⟨rows,ok⟩ := all_certified i quad forced budget
  exact sound _ rows ok g degree j sectionBit
end Binary57.Cost
