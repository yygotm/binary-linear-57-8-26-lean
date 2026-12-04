import Binary57.NineOneModeRows0
import Binary57.NineOneModeRows1
import Binary57.NineOneModeRows2
import Binary57.NineOneModeRows3
import Binary57.NineOneModeRows4
import Binary57.NineOneModeSound
namespace Binary57.NineOneModes

theorem table : ∀ i:Fin 14,checked (spectra[i.val]!)=true := by
  intro i
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13

theorem exclusions (A:List ℕ) (h:A∈spectra) (p q:Row)
    (I:Reach (insideHist A[8]!) 16 0 (limit A) empty 7 p)
    (O:Reach (outsideHist A) 8 1 (limit A) empty 7 q)
    (sum:p.products+q.products=32) (pass:passes p q (limit A)=true) : False := by
  obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp h
  have t:=table ⟨i,by simpa only [show spectra.length=14 by decide] using hi⟩
  have e:spectra[i]! = A:=by rwa [getElem!_pos spectra i hi]
  change checked (spectra[i]!) = true at t
  rw [e] at t
  exact excludes_checked t p q I O sum pass

end Binary57.NineOneModes
