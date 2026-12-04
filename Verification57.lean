import Binary57.NoThirteen112
import Binary57.Audit
import Binary57.Control
import BinaryD26

namespace Verification57

theorem noCode57 : Binary58.NoCode 57 8 26 :=
  Binary57.noCode57_of_D26 BinaryD26.no_55_7_26

theorem leastLength : IsLeast {n : ℕ | ¬ Binary58.NoCode n 8 26} 58 := by
  refine ⟨Binary57.Control.not_noCode58, ?_⟩
  intro n hn
  by_contra! h
  exact hn (Binary57.Audit.pad_shorter (by omega) noCode57)

#print axioms noCode57
#print axioms leastLength

end Verification57
