import Binary57.CostCircuits
namespace Binary57.Cost
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def weightsG2 : Array Nat := #[0, 2, 2, 2, 2, 2, 2, 4, 2, 4, 4, 4, 4, 4, 4, 6, 2, 4, 4, 4, 4, 4, 4, 6, 2, 4, 4, 4, 4, 4, 4, 6, 2, 4, 4, 4, 4, 4, 4, 6, 2, 4, 4, 4, 4, 4, 4, 6, 2, 4, 4, 4, 4, 4, 4, 6, 4, 6, 6, 6, 6, 6, 6, 8, 3, 3, 3, 5, 3, 5, 5, 5, 3, 3, 3, 5, 3, 5, 5, 5, 3, 3, 3, 5, 3, 5, 5, 5, 5, 5, 5, 7, 5, 7, 7, 7, 3, 3, 3, 5, 3, 5, 5, 5, 5, 5, 5, 7, 5, 7, 7, 7, 5, 5, 5, 7, 5, 7, 7, 7, 5, 5, 5, 7, 5, 7, 7, 7]
def partG2_0 : List (Nat × List (Nat × List Nat)) := [
(9144532111815337854,[(4,circuit0), (4,circuit1)]),
(9144420401420560254,[(4,circuit2), (4,circuit3)]),
(9115822103988765054,[(4,circuit4), (4,circuit5)]),
(9141141217954487166,[(4,circuit6), (4,circuit7)]),
(9132663983302360446,[(4,circuit8), (4,circuit9)]),
(9132697408451100030,[(4,circuit10), (2,circuit11), (2,circuit12), (2,circuit13), (2,circuit14), (2,circuit15)]),
(9141108672401628030,[(4,circuit16), (2,circuit17), (2,circuit18), (2,circuit19), (2,circuit20), (2,circuit21)]),
(9141042649959095166,[(4,circuit22), (4,circuit3)]),
(9132710550850485630,[(4,circuit23), (2,circuit11), (2,circuit12), (2,circuit24), (2,circuit14), (2,circuit15)]),
(9132598271305432446,[(4,circuit25), (4,circuit3)]),
(9141154670799477630,[(4,circuit26), (2,circuit17), (2,circuit18), (2,circuit27), (2,circuit20), (2,circuit21)]),
(9115808858107511166,[(4,circuit4), (4,circuit28)]),
(9144486320381224830,[(4,circuit29), (2,circuit30), (2,circuit31), (2,circuit32), (2,circuit33), (2,circuit34)]),
(9144519176379688830,[(4,circuit35), (2,circuit30), (2,circuit31), (2,circuit36), (2,circuit33), (2,circuit34)]),
(9115775743404376446,[(4,circuit4), (4,circuit37)])]
def entriesG2 := partG2_0
end Binary57.Cost
