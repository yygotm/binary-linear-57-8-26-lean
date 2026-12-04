import Binary57.FastScalar
import Binary57.Rank36Pilot
namespace Binary57.LocalPrices
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem rank36_fast_pilot :
    scalarCheck rank36Pilot rank36PilotRows 10 rank36PilotChar 41=true := by decide +kernel

theorem rank36_bad_price :
    scalarCheck {rank36Pilot with price:=fun i=>if i=0 then 100000000 else rank36Pilot.price i}
      rank36PilotRows 10 rank36PilotChar 41=false := by decide +kernel
end Binary57.LocalPrices
