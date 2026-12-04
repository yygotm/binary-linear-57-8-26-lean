import Binary57.CostCircuits
namespace Binary57.Cost
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def weightsG4 : Array Nat := #[0, 2, 2, 4, 2, 4, 2, 4, 2, 4, 4, 6, 4, 6, 4, 6, 2, 4, 4, 6, 4, 6, 4, 6, 2, 4, 4, 6, 4, 6, 4, 6, 2, 4, 4, 6, 4, 6, 4, 6, 2, 4, 4, 6, 4, 6, 4, 6, 2, 4, 4, 6, 4, 6, 4, 6, 4, 6, 6, 8, 6, 8, 6, 8, 3, 3, 3, 3, 3, 3, 5, 5, 3, 3, 3, 3, 3, 3, 5, 5, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 5, 5, 5, 5, 5, 5, 7, 7, 5, 5, 5, 5, 5, 5, 7, 7]
def partG4_0 : List (Nat × List (Nat × List Nat)) := [
(16048432058979825630,[(4,circuit38), (4,circuit39)]),
(17771196911642583030,[(4,circuit40), (4,circuit41)]),
(9132697408451100030,[(4,circuit11), (4,circuit42)]),
(16031609531078769630,[(4,circuit38), (4,circuit39)]),
(9141108672401628030,[(4,circuit43), (4,circuit44)]),
(17796430703494167030,[(4,circuit45), (4,circuit46)]),
(17771045774049648630,[(4,circuit47), (4,circuit48)]),
(16048556911773988830,[(4,circuit49), (4,circuit50)]),
(9132710550850485630,[(4,circuit11), (4,circuit42)]),
(9141154670799477630,[(4,circuit51), (4,circuit52)]),
(16031668671876004830,[(4,circuit49), (4,circuit50)]),
(17796378133896624630,[(4,circuit45), (4,circuit46)]),
(17757587751728803830,[(4,circuit47), (4,circuit48)]),
(9144486320381224830,[(4,circuit43), (4,circuit44)]),
(16063697186884939230,[(4,circuit53), (4,circuit54)]),
(9144519176379688830,[(4,circuit51), (4,circuit52)])]
def partG4_1 : List (Nat × List (Nat × List Nat)) := [
(17757686319724195830,[(4,circuit40), (4,circuit41)]),
(16063631474888011230,[(4,circuit53), (4,circuit54)])]
def entriesG4 := partG4_0 ++ partG4_1
end Binary57.Cost
