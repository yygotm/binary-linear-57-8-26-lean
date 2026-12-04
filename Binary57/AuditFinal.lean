import Binary57.NoThirteen112
import Binary57.Control

namespace Binary57.AuditFinal

#check Binary57.ThirteenFive.no_five_thirteen
#check Binary57.Chart.no_thirteen24
#check Binary57.noCode57_of_D26

theorem expanded :
    (¬ ∃ C : Submodule (ZMod 2) (Fin 55 → ZMod 2),
      Module.finrank (ZMod 2) C = 7 ∧
        ∀ x : Fin 55 → ZMod 2, x ∈ C → x ≠ 0 → 26 ≤ hammingNorm x) →
    (¬ ∃ C : Submodule (ZMod 2) (Fin 57 → ZMod 2),
      Module.finrank (ZMod 2) C = 8 ∧
        ∀ x : Fin 57 → ZMod 2, x ∈ C → x ≠ 0 → 26 ≤ hammingNorm x) :=
  Binary57.noCode57_of_D26

#check expanded

#print axioms Binary57.ThirteenFive.no_five_thirteen
#print axioms Binary57.Chart.no_thirteen24
#print axioms Binary57.noCode57_of_D26
#print axioms expanded

end Binary57.AuditFinal
