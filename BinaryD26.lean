import BinaryD26.HighWeights
import BinaryD26.Weight48
import BinaryD26.Weight40
import BinaryD26.Weight36

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped Classical

 
theorem no_55_7_26 : Binary58.NoCode 55 7 26 := by
  rintro ⟨C, hk, hd⟩
  obtain ⟨E, he, hm, even⟩ := make_even (d := 13) C 0 hd (by decide)
  have rankE : rank E = 7 := he.trans hk
  apply no_if_low_weights rankE hm even
  intro x
  have w := weight_mem55 rankE hm even x
  have h36 := exclude36 rankE hm x
  have h38 := exclude38 rankE hm even x
  have h40 := exclude40 rankE hm even x
  have h44 := exclude44 rankE hm even x
  have h48 := exclude48 rankE hm even x
  have h52 := exclude52 rankE hm even x
  have h54 := exclude54 rankE hm even x
  simp only [weights55, Finset.mem_insert, Finset.mem_singleton] at w
  omega

end BinaryD26

#print axioms BinaryD26.no_55_7_26
