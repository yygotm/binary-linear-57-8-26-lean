import Binary57.ThirteenFortyModel1Hit0
import Binary57.ThirteenFortyModel1Hit1
import Binary57.ThirteenFortyModel1Hit2
import Binary57.ThirteenFortyModel1Hit3
import Binary57.ThirteenFortyModel1Hit4
import Binary57.ThirteenFortyModel1Hit5
import Binary57.ThirteenFortyModel1Hit6
import Binary57.ThirteenFortyModel1Hit7
import Binary57.ThirteenFortyModel1Price0
import Binary57.ThirteenFortyModel1Price1
import Binary57.ThirteenFortyModel1Price2
import Binary57.ThirteenFortyModel1Price3
import Binary57.ThirteenFortyModel1Price4
import Binary57.ThirteenFortyModel1Price5
import Binary57.ThirteenFortyModel1Price6
import Binary57.ThirteenFortyModel1Price7
import Binary57.ThirteenFortyMeaning
namespace Binary57.LocalPrices.EvenAux.M1

theorem allHits : ∀ x j,data.hitOK x j := by
  intro x j
  have h:x.val<64:=x.isLt
  have cover:x.val=0+x.val%8 ∨ x.val=8+x.val%8 ∨ x.val=16+x.val%8 ∨ x.val=24+x.val%8 ∨ x.val=32+x.val%8 ∨ x.val=40+x.val%8 ∨ x.val=48+x.val%8 ∨ x.val=56+x.val%8:=by omega
  rcases cover with eq|eq|eq|eq|eq|eq|eq|eq
  · have e0:x=(⟨0+(x.val%8),by omega⟩:Fin 64):=Fin.ext eq
    rw [e0]
    exact hit0 ⟨x.val%8,by omega⟩ j
  · have e0:x=(⟨8+(x.val%8),by omega⟩:Fin 64):=Fin.ext eq
    rw [e0]
    exact hit1 ⟨x.val%8,by omega⟩ j
  · have e0:x=(⟨16+(x.val%8),by omega⟩:Fin 64):=Fin.ext eq
    rw [e0]
    exact hit2 ⟨x.val%8,by omega⟩ j
  · have e0:x=(⟨24+(x.val%8),by omega⟩:Fin 64):=Fin.ext eq
    rw [e0]
    exact hit3 ⟨x.val%8,by omega⟩ j
  · have e0:x=(⟨32+(x.val%8),by omega⟩:Fin 64):=Fin.ext eq
    rw [e0]
    exact hit4 ⟨x.val%8,by omega⟩ j
  · have e0:x=(⟨40+(x.val%8),by omega⟩:Fin 64):=Fin.ext eq
    rw [e0]
    exact hit5 ⟨x.val%8,by omega⟩ j
  · have e0:x=(⟨48+(x.val%8),by omega⟩:Fin 64):=Fin.ext eq
    rw [e0]
    exact hit6 ⟨x.val%8,by omega⟩ j
  · have e0:x=(⟨56+(x.val%8),by omega⟩:Fin 64):=Fin.ext eq
    rw [e0]
    exact hit7 ⟨x.val%8,by omega⟩ j

theorem allPrices : ∀ x j,PricePair data x j := by
  intro x j
  have h:x.val<32:=x.isLt
  have cover:x.val=0+x.val%4 ∨ x.val=4+x.val%4 ∨ x.val=8+x.val%4 ∨ x.val=12+x.val%4 ∨ x.val=16+x.val%4 ∨ x.val=20+x.val%4 ∨ x.val=24+x.val%4 ∨ x.val=28+x.val%4:=by omega
  rcases cover with eq|eq|eq|eq|eq|eq|eq|eq
  · have e0:x=(⟨0+(x.val%4),by omega⟩:Fin 32):=Fin.ext eq
    rw [e0]
    exact price0 ⟨x.val%4,by omega⟩ j
  · have e0:x=(⟨4+(x.val%4),by omega⟩:Fin 32):=Fin.ext eq
    rw [e0]
    exact price1 ⟨x.val%4,by omega⟩ j
  · have e0:x=(⟨8+(x.val%4),by omega⟩:Fin 32):=Fin.ext eq
    rw [e0]
    exact price2 ⟨x.val%4,by omega⟩ j
  · have e0:x=(⟨12+(x.val%4),by omega⟩:Fin 32):=Fin.ext eq
    rw [e0]
    exact price3 ⟨x.val%4,by omega⟩ j
  · have e0:x=(⟨16+(x.val%4),by omega⟩:Fin 32):=Fin.ext eq
    rw [e0]
    exact price4 ⟨x.val%4,by omega⟩ j
  · have e0:x=(⟨20+(x.val%4),by omega⟩:Fin 32):=Fin.ext eq
    rw [e0]
    exact price5 ⟨x.val%4,by omega⟩ j
  · have e0:x=(⟨24+(x.val%4),by omega⟩:Fin 32):=Fin.ext eq
    rw [e0]
    exact price6 ⟨x.val%4,by omega⟩ j
  · have e0:x=(⟨28+(x.val%4),by omega⟩:Fin 32):=Fin.ext eq
    rw [e0]
    exact price7 ⟨x.val%4,by omega⟩ j

theorem verified : Verified data := ⟨rows,free,zero,allHits,shape,allPrices⟩
end Binary57.LocalPrices.EvenAux.M1
