import Binary57.NineOneAggregate
import Binary57.NineOneModeTable
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

theorem counts:(types 0).length=10 ∧ (types 1).length=14:=by decide +kernel

theorem firstChunk :
    ((states ((types 0)[0]!).2.2).flatMap fun x=>
      (List.range 5).filterMap (fun e=>distribution ((types 0)[0]!).1 ((types 0)[0]!).2.1 e x)).all
        (fun A=>Binary57.NineOneModes.spectra.contains A)=true := by decide +kernel

end Binary57.NineOneAggregate
