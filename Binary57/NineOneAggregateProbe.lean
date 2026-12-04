import Binary57.NineOneAggregate
namespace Binary57.NineOneAggregate
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

#eval (types 0).length
#eval (types 1).length
#eval (types 0).map fun t=>(t.1,t.2.1,(states t.2.2).length)
example : hyp 6=0 := by decide +kernel
example : (mass 0 0)=8 := by decide +kernel
example : (types 0).length=10 := by decide

end Binary57.NineOneAggregate
