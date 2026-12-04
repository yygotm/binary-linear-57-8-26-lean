import Binary57.ExceptionalPair
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 6144

theorem high_disjoint {C : BinaryCode 57} (hd : HasMinDistanceAtLeast C 26) {e v:C}
    (ew : wt e.val=44) (vw : wt v.val=44) (different:e≠v) :
    ∀ i,e.val i=0 → v.val i≠0 := by
  have nz : (e+v).val≠0 := fun z => different (Subtype.ext ((add_eq_zero_iff_eq _ _).mp z))
  have w := hd _ (e+v).property nz
  have eq := joint_zeros e.val v.val
  change 26≤wt (e.val+v.val) at w
  rw [ew,vw] at eq
  have empty : (Finset.univ.filter (fun i => e.val i=0 ∧ v.val i=0)).card=0 := by omega
  intro i a b
  have h : i∈Finset.univ.filter (fun j => e.val j=0 ∧ v.val j=0) := Finset.mem_filter.mpr ⟨Finset.mem_univ i,a,b⟩
  rw [Finset.card_eq_zero.mp empty] at h; exact Finset.notMem_empty i h

 

theorem residual_agree {C : BinaryCode 57} (hd : HasMinDistanceAtLeast C 26)
    {e:C} (ew : wt e.val=44) (x y:C) (S : Finset (Fin 57)) (small:S.card≤3)
    (same:∀ i,e.val i=0 → i∉S → x.val i=y.val i) :
    ∀ i,e.val i=0 → x.val i=y.val i := by
  let f := puncture e.val C
  have mem : f (x+y)∈f.range := ⟨_,rfl⟩
  have sub : Finset.univ.filter (fun i => f (x+y) i≠0) ⊆ S := by
    intro i hi; contrapose! hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_not]
    change (if e.val i=0 then x.val i+y.val i else 0)=0
    split_ifs with z
    · rw [same i z hi,CharTwo.add_self_eq_zero]
    · rfl
  have cap := Finset.card_le_card sub
  change hammingNorm (f (x+y))≤S.card at cap
  have zero : f (x+y)=0 := by
    by_contra ne
    have d := residual_distance hd e _ mem ne
    change 26-wt e.val/2≤hammingNorm (f (x+y)) at d; omega
  intro i hi
  have a := congrFun zero i
  change (if e.val i=0 then x.val i+y.val i else 0)=0 at a
  rw [if_pos hi] at a
  exact (by decide : ∀ a b:F,a+b=0 → a=b) _ _ a

theorem no_other_high {C : BinaryCode 57} (hd : HasMinDistanceAtLeast C 26)
    {e d c:C} {p : Fin 57} (ew : wt e.val=44) (dw : wt d.val=42)
    (cw : wt c.val=26) (sum : e+d=c) (ep : e.val p=0) (dp : d.val p=0) :
    ∀ v:C,wt v.val=44 → v=e := by
  intro v vw
  by_contra diff
  have dis := high_disjoint hd ew vw (Ne.symm diff)
  have uniq := single_zero ew dw cw sum ep dp
  have eq := residual_agree hd ew d v {p} (by simp) (fun i ei off => by
    have dn : d.val i≠0 := fun z => off (Finset.mem_singleton.mpr (uniq i ei z))
    exact ((Binary60.Low.bitCases _).resolve_left dn).trans ((Binary60.Low.bitCases _).resolve_left (dis i ei)).symm)
  exact dis p ep ((eq p ep).symm.trans dp)

theorem unique_column {C : BinaryCode 57} (hd : HasMinDistanceAtLeast C 26)
    {e d c d' c':C} {p p' : Fin 57} (ew : wt e.val=44)
    (dw : wt d.val=42) (cw : wt c.val=26) (s : e+d=c) (ep : e.val p=0) (dp : d.val p=0)
    (dw' : wt d'.val=42) (cw' : wt c'.val=26) (s' : e+d'=c') (ep' : e.val p'=0) (dp' : d'.val p'=0) : p=p' := by
  have u := single_zero ew dw cw s ep dp
  have v := single_zero ew dw' cw' s' ep' dp'
  have le : ({p,p'}:Finset (Fin 57)).card≤3 := by
    have h := Finset.card_insert_le p ({p'}:Finset (Fin 57)); simp at h; omega
  have eq := residual_agree hd ew d d' {p,p'} le (fun i ei off => by
    have na : d.val i≠0 := fun z => off (by simp [u i ei z])
    have nb : d'.val i≠0 := fun z => off (by simp [v i ei z])
    exact ((Binary60.Low.bitCases _).resolve_left na).trans ((Binary60.Low.bitCases _).resolve_left nb).symm)
  exact v p ep ((eq p ep).symm.trans dp)

end Binary57.Marks
