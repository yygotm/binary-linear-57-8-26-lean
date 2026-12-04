import Binary57.ScalarOptions
import Binary57.ScalarSeven
namespace Binary57.LocalPrices
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def rank36PilotRows (i:Fin 63):ScalarRow :=
  #[⟨8,0,3,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨0,0,0,true⟩,⟨3,0,0,true⟩,⟨0,0,0,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨0,0,0,true⟩,⟨3,0,0,true⟩,⟨0,0,0,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨0,0,0,true⟩,⟨1,0,0,true⟩,⟨2,0,0,true⟩,⟨1,0,0,true⟩,⟨0,0,0,true⟩,⟨1,0,0,true⟩,⟨0,0,0,true⟩,⟨3,0,0,true⟩,⟨0,0,0,true⟩,⟨1,0,0,true⟩,⟨0,0,0,true⟩,⟨3,0,0,true⟩,⟨0,0,0,true⟩,⟨3,0,0,true⟩,⟨0,0,0,true⟩,⟨3,0,0,true⟩,⟨2,0,0,true⟩][i.val]!
def rank36Pilot : Table 63 8 where
  denominator := 8
  slope := fun j=>#[-160,-160,-159,-159,-159,-159,-159,-159][j.val]!
  price := fun i=>#[128,12,0,12,0,1276,0,12,0,1276,0,1276,0,-1268,0,12,0,12,0,12,0,1276,0,12,0,1276,0,1276,0,1276,0,12,0,12,0,12,0,1276,0,12,0,1276,0,1276,0,1276,0,1276,0,1276,0,1276,0,12,0,1276,0,12,0,12,0,12,0][i.val]!
def rank36PilotChar (j:Fin 8) (i:Fin 63):ℤ :=
  if ScalarSeven.parity (#[0,1,15,30,46,50,52,56][j.val]! &&& (i.val+1)) 6=0 then 1 else -1
theorem rank36PilotOK : scalarOK rank36Pilot rank36PilotRows 10 rank36PilotChar 41 := by decide +kernel
end Binary57.LocalPrices
