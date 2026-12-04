import Binary57.NineOneProfiles0At0
import Binary57.NineOneProfiles0At3
import Binary57.NineOneProfiles0At6
import Binary57.NineOneProfiles0At9
import Binary57.NineOneProfiles1At0
import Binary57.NineOneProfiles1At3
import Binary57.NineOneProfiles1At6
import Binary57.NineOneProfiles1At9
import Binary57.NineOneProfiles1At12
import Binary57.NineOneAggregateSound
import Binary57.NineOneAggregatePilot
namespace Binary57.NineOneAggregate
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem profiles_zero (i:Fin 10):checkProfile ((types 0)[i.val]!)=true := by
  fin_cases i
  · exact profile0At0
  · exact profile0At1
  · exact profile0At2
  · exact profile0At3
  · exact profile0At4
  · exact profile0At5
  · exact profile0At6
  · exact profile0At7
  · exact profile0At8
  · exact profile0At9

theorem profiles_one (i:Fin 14):checkProfile ((types 1)[i.val]!)=true := by
  fin_cases i
  · exact profile1At0
  · exact profile1At1
  · exact profile1At2
  · exact profile1At3
  · exact profile1At4
  · exact profile1At5
  · exact profile1At6
  · exact profile1At7
  · exact profile1At8
  · exact profile1At9
  · exact profile1At10
  · exact profile1At11
  · exact profile1At12
  · exact profile1At13

theorem profile_member (t:Fin 2) (a:Bool × ℕ × List Row) (h:a∈types t):checkProfile a=true := by
  obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp h
  have e:(types t)[i]! = a:=by rwa [getElem!_pos (types t) i hi]
  rw [←e]
  have tt : t=0 ∨ t=1 := (by decide : ∀ t:Fin 2,t=0 ∨ t=1) t
  rcases tt with rfl|rfl
  · exact profiles_zero ⟨i,by simpa only [counts.1] using hi⟩
  · exact profiles_one ⟨i,by simpa only [counts.2] using hi⟩

theorem spectra_subset (t:Fin 2) (p:Bool × ℕ × List Row) (m:p∈types t)
    (x:Totals) (e:ℕ) (cap:e<5) (h:PickTotals p.2.2 empty x) (a:List ℕ)
    (ok:distribution p.1 p.2.1 e x=some a) : a∈Binary57.NineOneModes.spectra := by
  have hit:=checkedSpectrum_complete p x e cap h a ok
  have yes:=List.all_eq_true.mp (profile_member t p m) a hit
  exact List.contains_iff_mem.mp yes

end Binary57.NineOneAggregate
