import Binary57.NineAux24TripleShapes

namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem even_block_word_weights (wide:Bool) (y:Word 7)
    (hy:sevenInside wide y) (nz:y≠0):
    wt y=2∨wt y=4∨wt y=6:=
  (by decide +kernel : ∀ (k:Bool) (w:Word 7),sevenInside k w→w≠0→wt w=2∨wt w=4∨wt w=6) wide y hy nz

def weightTriple (U:Fin 3→Word 7) (a b c:ℕ):Prop :=
  ∃ p:Equiv.Perm (Fin 3),wt (U (p 0))=a ∧ wt (U (p 1))=b ∧ wt (U (p 2))=c

private theorem triple_order (U:Fin 3→Word 7) (a b c:ℕ) (i j k:Fin 3)
    (ij:i≠j) (ik:i≠k) (jk:j≠k) (ui:wt (U i)=a) (uj:wt (U j)=b) (uk:wt (U k)=c):
    weightTriple U a b c:=by
  let f:Fin 3→Fin 3:=![i,j,k]
  have fi:Function.Injective f:=(by decide : ∀ i j k:Fin 3,
    i≠j→i≠k→j≠k→∀ a b:Fin 3,(![i,j,k]:Fin 3→Fin 3) a=![i,j,k] b→a=b) i j k ij ik jk
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,ui,uj,uk⟩

theorem narrow_triple_weights (U:Fin 3→Word 7)
    (w:∀ i,wt (U i)=2∨wt (U i)=4∨wt (U i)=6) (sum:(∑ i:Fin 3,(wt (U i):ℤ))=14):
    weightTriple U 6 6 2 ∨ weightTriple U 6 4 4:=by
  rw [Fin.sum_univ_three] at sum
  have z (a b c:ℕ) (x:a=2∨a=4∨a=6) (y:b=2∨b=4∨b=6) (z:c=2∨c=4∨c=6)
      (s:(a:ℤ)+(b:ℤ)+(c:ℤ)=14):
      (a=6∧b=6∧c=2)∨(a=6∧b=2∧c=6)∨(a=2∧b=6∧c=6)∨
      (a=6∧b=4∧c=4)∨(a=4∧b=6∧c=4)∨(a=4∧b=4∧c=6):=by
    rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;> rcases z with rfl|rfl|rfl <;> first | decide | omega
  rcases z _ _ _ (w 0) (w 1) (w 2) sum with e|e|e|e|e|e
  · exact Or.inl (triple_order U _ _ _ 0 1 2 (by decide) (by decide) (by decide) e.1 e.2.1 e.2.2)
  · exact Or.inl (triple_order U _ _ _ 0 2 1 (by decide) (by decide) (by decide) e.1 e.2.2 e.2.1)
  · exact Or.inl (triple_order U _ _ _ 1 2 0 (by decide) (by decide) (by decide) e.2.1 e.2.2 e.1)
  · exact Or.inr (triple_order U _ _ _ 0 1 2 (by decide) (by decide) (by decide) e.1 e.2.1 e.2.2)
  · exact Or.inr (triple_order U _ _ _ 1 0 2 (by decide) (by decide) (by decide) e.2.1 e.1 e.2.2)
  · exact Or.inr (triple_order U _ _ _ 2 0 1 (by decide) (by decide) (by decide) e.2.2 e.1 e.2.1)

theorem wide_triple_weights (U:Fin 3→Word 7)
    (w:∀ i,wt (U i)=2∨wt (U i)=4∨wt (U i)=6) (sum:(∑ i:Fin 3,(wt (U i):ℤ))=12)
    (twos:∀ i j,wt (U i)=2→wt (U j)=2→i=j):
    weightTriple U 6 2 4 ∨ (∀ i,wt (U i)=4):=by
  rw [Fin.sum_univ_three] at sum
  have z (a b c:ℕ) (x:a=2∨a=4∨a=6) (y:b=2∨b=4∨b=6) (z:c=2∨c=4∨c=6)
      (s:(a:ℤ)+(b:ℤ)+(c:ℤ)=12):
      (a=6∧b=2∧c=4)∨(a=6∧b=4∧c=2)∨(a=2∧b=6∧c=4)∨
      (a=4∧b=6∧c=2)∨(a=2∧b=4∧c=6)∨(a=4∧b=2∧c=6)∨(a=4∧b=4∧c=4):=by
    rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;> rcases z with rfl|rfl|rfl <;> first | decide | omega
  rcases z _ _ _ (w 0) (w 1) (w 2) sum with e|e|e|e|e|e|e
  · exact Or.inl (triple_order U _ _ _ 0 1 2 (by decide) (by decide) (by decide) e.1 e.2.1 e.2.2)
  · exact Or.inl (triple_order U _ _ _ 0 2 1 (by decide) (by decide) (by decide) e.1 e.2.2 e.2.1)
  · exact Or.inl (triple_order U _ _ _ 1 0 2 (by decide) (by decide) (by decide) e.2.1 e.1 e.2.2)
  · exact Or.inl (triple_order U _ _ _ 1 2 0 (by decide) (by decide) (by decide) e.2.1 e.2.2 e.1)
  · exact Or.inl (triple_order U _ _ _ 2 0 1 (by decide) (by decide) (by decide) e.2.2 e.1 e.2.1)
  · exact Or.inl (triple_order U _ _ _ 2 1 0 (by decide) (by decide) (by decide) e.2.2 e.2.1 e.1)
  · exact Or.inr (fun i=>by fin_cases i <;> first | exact e.1 | exact e.2.1 | exact e.2.2)

end Binary57.NineAux24
