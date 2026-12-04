import Binary57.ThirteenFiveCanonical
import Binary57.ThirteenFiveCoordinates
import Binary57.FamilyThirteen03Close

namespace Binary57.ThirteenFive
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EightOdd LocalPrices NineQuotient28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

def rankFiveForm (x:Word 6):F:=
  let (k,v):=splitFourTwo x
  halfBit (encodePlane v)+(if k=0 then 0 else 1)

def rankFiveEval (x:Word 6):Word 8:=
  let (k,v):=splitFourTwo x
  encodePlane v+k 1 • maskW

def rankFiveRoot : Word 6:=unit 6 4

def rankFiveFormula (x:Word 6):ℤ:=
  let (k,v):=splitFourTwo x
  (wt (rankFiveEval x):ℤ)-2*(rankFiveForm x).val-
    (if k=0 then (if v=0∨encodePlane v∈canonicalGamma then 0 else 4) else 2)+
    4*(if x=rankFiveRoot then 1 else 0)

def rankFiveMarks : Finset (Word 6):=
  Finset.univ.filter (fun x=>x≠0∧rankFiveFormula x=4)

theorem rank_five_values :
    (∀ x:Word 6,FamilyThirteen03.data.form x=rankFiveForm x) ∧
    (∀ x≠0,FamilyThirteen03.data.mass x=FamilyThirteen03.data.geometricHeight rankFiveMarks x):=by decide +kernel

end Binary57.ThirteenFive
