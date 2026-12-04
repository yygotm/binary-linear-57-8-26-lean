import Binary57.RamseyEightDegree4
namespace Binary57.RamseyEight
set_option maxRecDepth 8192
def bad4Check : Bool :=
  Rup.check (formula rows 4).clauses [
    ([(10,false)],[10000,337,1]),
    ([(11,false)],[339,337,2]),
    ([(19,false)],[339,338,7]),
    ([(12,false)],[340,337,3]),
    ([(20,false)],[340,338,8]),
    ([(28,false)],[340,339,12]),
    ([],[347,348,344,346,345,349,200])]
theorem bad4_rejected : bad4Check=false := by decide +kernel
end Binary57.RamseyEight
