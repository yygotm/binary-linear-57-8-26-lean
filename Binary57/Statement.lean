import Binary58.Statement

namespace Binary57

abbrev D26 := Binary58.NoCode 55 7 26

 
def Statement : Prop :=
  ¬ ∃ C : Submodule (ZMod 2) (Fin 57 → ZMod 2),
    Module.finrank (ZMod 2) C = 8 ∧
    ∀ x : Fin 57 → ZMod 2, x ∈ C → x ≠ 0 → 26 ≤ hammingNorm x

theorem statement_iff : Statement ↔ Binary58.NoCode 57 8 26 := Iff.rfl

end Binary57
