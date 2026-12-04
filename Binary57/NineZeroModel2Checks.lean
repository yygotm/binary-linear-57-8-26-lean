import Binary57.NineZeroModel2Hit0
import Binary57.NineZeroModel2Hit1
import Binary57.NineZeroModel2Hit2
import Binary57.NineZeroModel2Hit3
import Binary57.NineZeroModel2Hit4
import Binary57.NineZeroModel2Hit5
import Binary57.NineZeroModel2Hit6
import Binary57.NineZeroModel2Hit7
import Binary57.NineZeroModel2Price0
import Binary57.NineZeroModel2Price1
import Binary57.NineZeroModel2Price2
import Binary57.NineZeroModel2Price3
import Binary57.NineZeroModel2Price4
import Binary57.NineZeroModel2Price5
import Binary57.NineZeroModel2Price6
import Binary57.NineZeroModel2Price7
namespace Binary57.NineZero.M2
open Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000


theorem allHits : ∀ x j,data.hitOK x j := by
  intro x j
  have h:x.val<64:=x.isLt
  have cover:x.val=0+x.val%8 ∨ x.val=8+x.val%8 ∨ x.val=16+x.val%8 ∨ x.val=24+x.val%8 ∨ x.val=32+x.val%8 ∨ x.val=40+x.val%8 ∨ x.val=48+x.val%8 ∨ x.val=56+x.val%8:=by omega
  rcases cover with eq|eq|eq|eq|eq|eq|eq|eq
  · have ex:x=(⟨0+x.val%8,by omega⟩:Fin 64):=Fin.ext eq
    rw [ex]
    exact hit0 ⟨x.val%8,by omega⟩ j
  · have ex:x=(⟨8+x.val%8,by omega⟩:Fin 64):=Fin.ext eq
    rw [ex]
    exact hit1 ⟨x.val%8,by omega⟩ j
  · have ex:x=(⟨16+x.val%8,by omega⟩:Fin 64):=Fin.ext eq
    rw [ex]
    exact hit2 ⟨x.val%8,by omega⟩ j
  · have ex:x=(⟨24+x.val%8,by omega⟩:Fin 64):=Fin.ext eq
    rw [ex]
    exact hit3 ⟨x.val%8,by omega⟩ j
  · have ex:x=(⟨32+x.val%8,by omega⟩:Fin 64):=Fin.ext eq
    rw [ex]
    exact hit4 ⟨x.val%8,by omega⟩ j
  · have ex:x=(⟨40+x.val%8,by omega⟩:Fin 64):=Fin.ext eq
    rw [ex]
    exact hit5 ⟨x.val%8,by omega⟩ j
  · have ex:x=(⟨48+x.val%8,by omega⟩:Fin 64):=Fin.ext eq
    rw [ex]
    exact hit6 ⟨x.val%8,by omega⟩ j
  · have ex:x=(⟨56+x.val%8,by omega⟩:Fin 64):=Fin.ext eq
    rw [ex]
    exact hit7 ⟨x.val%8,by omega⟩ j

theorem allPrices : ∀ x j,ninePair data x j := by
  intro x j
  have h:x.val<32:=x.isLt
  have cover:x.val=0+x.val%4 ∨ x.val=4+x.val%4 ∨ x.val=8+x.val%4 ∨ x.val=12+x.val%4 ∨ x.val=16+x.val%4 ∨ x.val=20+x.val%4 ∨ x.val=24+x.val%4 ∨ x.val=28+x.val%4:=by omega
  rcases cover with eq|eq|eq|eq|eq|eq|eq|eq
  · have ex:x=(⟨0+x.val%4,by omega⟩:Fin 32):=Fin.ext eq
    rw [ex]
    exact price0 ⟨x.val%4,by omega⟩ j
  · have ex:x=(⟨4+x.val%4,by omega⟩:Fin 32):=Fin.ext eq
    rw [ex]
    exact price1 ⟨x.val%4,by omega⟩ j
  · have ex:x=(⟨8+x.val%4,by omega⟩:Fin 32):=Fin.ext eq
    rw [ex]
    exact price2 ⟨x.val%4,by omega⟩ j
  · have ex:x=(⟨12+x.val%4,by omega⟩:Fin 32):=Fin.ext eq
    rw [ex]
    exact price3 ⟨x.val%4,by omega⟩ j
  · have ex:x=(⟨16+x.val%4,by omega⟩:Fin 32):=Fin.ext eq
    rw [ex]
    exact price4 ⟨x.val%4,by omega⟩ j
  · have ex:x=(⟨20+x.val%4,by omega⟩:Fin 32):=Fin.ext eq
    rw [ex]
    exact price5 ⟨x.val%4,by omega⟩ j
  · have ex:x=(⟨24+x.val%4,by omega⟩:Fin 32):=Fin.ext eq
    rw [ex]
    exact price6 ⟨x.val%4,by omega⟩ j
  · have ex:x=(⟨28+x.val%4,by omega⟩:Fin 32):=Fin.ext eq
    rw [ex]
    exact price7 ⟨x.val%4,by omega⟩ j

end Binary57.NineZero.M2
