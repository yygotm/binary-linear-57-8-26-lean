import Binary57.NineOneAggregatePruned
namespace Binary57.NineOneAggregate

def checkProfile (r:Bool × ℕ × List Row):Bool :=
  (checkedSpectrum r).all
    (fun A=>Binary57.NineOneModes.spectra.contains A)

end Binary57.NineOneAggregate
