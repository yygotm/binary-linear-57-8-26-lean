import Binary57.SevenFourAxes
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic PairNormal
open LocalPrices.Seven4 (v)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {C:BinaryCode 57} (D:Chart C 6 2)

private theorem combine_unit (B:Fin 6→Word 6) (i:Fin 6):combinePoints B (unit 6 i)=B i:=by
  rw [combine_eq]
  simp [unit,Pi.single_apply,ite_smul]

private theorem z_image (B:Fin 6→Word 6) (i:Fin 4):
    combinePoints B (modelMarks4 (i.castAdd 3))=(![B 0,B 0+B 2,B 1,B 1+B 2]:Fin 4→Word 6) i:=by
  have law : ∀ i:Fin 4,modelMarks4 (i.castAdd 3)=
      (![unit 6 0,unit 6 0+unit 6 2,unit 6 1,unit 6 1+unit 6 2]:Fin 4→Word 6) i:=by decide +kernel
  rw [law]
  fin_cases i
  · exact combine_unit B 0
  · exact (map_add (combinePoints B) _ _).trans (congrArg₂ (·+·) (combine_unit B 0) (combine_unit B 2))
  · exact combine_unit B 1
  · exact (map_add (combinePoints B) _ _).trans (congrArg₂ (·+·) (combine_unit B 1) (combine_unit B 2))

private theorem y_image (B:Fin 6→Word 6) (i:Fin 3):
    combinePoints B (modelMarks4 (i.natAdd 4))=(![B 3,B 3+B 5,B 4]:Fin 3→Word 6) i:=by
  have law : ∀ i:Fin 3,modelMarks4 (i.natAdd 4)=
      (![unit 6 3,unit 6 3+unit 6 5,unit 6 4]:Fin 3→Word 6) i:=by decide +kernel
  rw [law]
  fin_cases i
  · exact combine_unit B 3
  · exact (map_add (combinePoints B) _ _).trans (congrArg₂ (·+·) (combine_unit B 3) (combine_unit B 5))
  · exact combine_unit B 4

private def form4 (c:F) (i j:Fin 6):F :=
  if (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) then c else seven4Q 0 (unit 6 i+unit 6 j)

private theorem form4_value : ∀ c:F,∀ i j:Fin 6,
    form4 c i j=seven4Q c (unit 6 i+unit 6 j):=by decide +kernel

private theorem form4_sym : ∀ c:F,∀ i j:Fin 6,form4 c i j=form4 c j i:=by decide +kernel

private theorem axes_pair_upper (ev:∀ x:C,2∣wt x.val) {m:D.nConst=7}
    (J:FourAxes D m) (i j:Fin 6) (h:i.val≤j.val):
    D.quotientPair ((![J.a,J.b,J.u,J.d,J.e,J.v0]:Fin 6→Word 6) i)
      ((![J.a,J.b,J.u,J.d,J.e,J.v0]:Fin 6→Word 6) j)=form4 (D.quotientPair J.b J.d) i j := by
  let c:=D.quotientPair J.b J.d
  have alt (x:Word 6):D.quotientPair x x=0:=Symplectic.alternating ev (D.word x 0)
  fin_cases i <;> fin_cases j
  · change D.quotientPair J.a J.a=0
    exact alt J.a
  · change D.quotientPair J.a J.b=1
    exact J.pab
  · change D.quotientPair J.a J.u=0
    exact J.pau
  · change D.quotientPair J.a J.d=0
    exact J.pad
  · change D.quotientPair J.a J.e=0
    exact J.pae
  · change D.quotientPair J.a J.v0=1
    exact J.pav
  · exact ((by decide : ¬ 1 ≤ 0) h).elim
  · change D.quotientPair J.b J.b=0
    exact alt J.b
  · change D.quotientPair J.b J.u=0
    exact J.pbu
  · change D.quotientPair J.b J.d=c
    exact rfl
  · change D.quotientPair J.b J.e=0
    exact J.pbe
  · change D.quotientPair J.b J.v0=1
    exact J.pbv
  · exact ((by decide : ¬ 2 ≤ 0) h).elim
  · exact ((by decide : ¬ 2 ≤ 1) h).elim
  · change D.quotientPair J.u J.u=0
    exact alt J.u
  · change D.quotientPair J.u J.d=1
    exact J.pud
  · change D.quotientPair J.u J.e=1
    exact J.pue
  · change D.quotientPair J.u J.v0=0
    exact J.puv
  · exact ((by decide : ¬ 3 ≤ 0) h).elim
  · exact ((by decide : ¬ 3 ≤ 1) h).elim
  · exact ((by decide : ¬ 3 ≤ 2) h).elim
  · change D.quotientPair J.d J.d=0
    exact alt J.d
  · change D.quotientPair J.d J.e=1
    exact J.pde
  · change D.quotientPair J.d J.v0=0
    exact J.pdv
  · exact ((by decide : ¬ 4 ≤ 0) h).elim
  · exact ((by decide : ¬ 4 ≤ 1) h).elim
  · exact ((by decide : ¬ 4 ≤ 2) h).elim
  · exact ((by decide : ¬ 4 ≤ 3) h).elim
  · change D.quotientPair J.e J.e=0
    exact alt J.e
  · change D.quotientPair J.e J.v0=0
    exact J.pev
  · exact ((by decide : ¬ 5 ≤ 0) h).elim
  · exact ((by decide : ¬ 5 ≤ 1) h).elim
  · exact ((by decide : ¬ 5 ≤ 2) h).elim
  · exact ((by decide : ¬ 5 ≤ 3) h).elim
  · exact ((by decide : ¬ 5 ≤ 4) h).elim
  · change D.quotientPair J.v0 J.v0=0
    exact alt J.v0


theorem four_mass_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=7) (empty:nonsing C=∅)
    (w:Word 7) (ell:wt w=4) (ran:(D.siteEval m).range=(Binary60.dotLin w).ker) :
    Nonempty (MassModel D v) := by
  obtain ⟨J⟩:=four_axes D hk hd ev hf hi br hr m empty w ell ran
  let B:Fin 6→Word 6:=![J.a,J.b,J.u,J.d,J.e,J.v0]
  let T:=combinePoints B
  let new : Fin 4⊕Fin 3≃Fin 7:=Equiv.ofBijective (Sum.elim (fun i:Fin 4=>i.castAdd 3)
    (fun i:Fin 3=>i.natAdd 4)) (by decide)
  let e':Equiv.Perm (Fin 7):=new.symm.trans J.k
  have marks (i:Fin 7):T (modelMarks4 i)=D.markedAt m (e' i):=by
    obtain ⟨j,rfl⟩:=new.surjective i
    have h:e' (new j)=J.k j:=by
      change J.k (new.symm (new j))=J.k j
      rw [new.symm_apply_apply]
    rw [h]
    cases j with
    | inl j => exact (z_image B j).trans (J.z j).symm
    | inr j => exact (y_image B j).trans (J.y j).symm
  have onto:Function.Surjective T:=by
    have l:Submodule.span F (Set.range (D.markedAt m))≤T.range:=by
      apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      obtain ⟨k,h⟩:=e'.surjective i
      exact ⟨modelMarks4 k,(marks k).trans (congrArg (D.markedAt m) h)⟩
    intro x
    exact l (J.spans x)
  let X:Word 6≃ₗ[F] Word 6:=LinearEquiv.ofBijective T ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  have q (i:Fin 6):D.qBase (X (unit 6 i))=0:=by
    change D.qBase (T (unit 6 i))=0
    rw [combine_unit]
    exact J.q i
  let c:=D.quotientPair J.b J.d
  have pair (i j:Fin 6):
      D.quotientPair (X (unit 6 i)) (X (unit 6 j))=seven4Q c (unit 6 i+unit 6 j):=by
    change D.quotientPair (T (unit 6 i)) (T (unit 6 j))=_
    rw [combine_unit,combine_unit,←form4_value]
    by_cases h:i.val≤j.val
    · exact axes_pair_upper D ev J i j h
    · exact (dot_comm _ _).trans ((axes_pair_upper D ev J j i (by omega)).trans (form4_sym c j i))
  exact attach_seven4 D hk ev br hr m X e' (coordinate_by_axes D hk ev br X c q pair) marks
end Binary57.Chart.SevenEval
