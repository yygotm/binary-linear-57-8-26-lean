import Binary57.Statement
import Binary60.D14Reduction
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators

private theorem two_sites (d26 : D26) {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    {i j : Fin 57} (hne : i≠j) (hn : column C i ≠ 0)
    (hz : ∀ x : C, x.val i=0 → x.val j=0) : False := by
  let f := lincol C i
  have hf : f≠0 := by intro he; apply hn; ext x; exact DFunLike.congr_fun he x
  let K := f.ker.map C.subtype
  have hr : rank K = Module.finrank F f.ker :=
    (Submodule.equivMapOfInjective C.subtype C.subtype_injective f.ker).finrank_eq.symm
  have r := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  change Module.finrank F C=8 at hk
  have kd : HasMinDistanceAtLeast K 26 := by
    rintro _ ⟨x,hx,rfl⟩; exact hd _ x.property
  have no : ¬ effective K ≤ 55 := fun h => d26 (Binary60.Distance14.compressed (C:=K) (N:=55) (k:=7) (by omega) kd h)
  have off := effective_away (C:=K) {i,j} (by
    rintro ⟨_,x,hx,rfl⟩ p hp
    have hi : x.val i=0 := hx
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hi
    · obtain rfl := Finset.mem_singleton.mp h
      exact hz x hi)
  simp only [Finset.card_insert_of_notMem (show i∉({j} : Finset (Fin 57)) by simpa using hne),Finset.card_singleton] at off
  omega

theorem projective (d26 : D26) {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) :
    full C ∧ Function.Injective (column C) := by
  have someSite : ∃ i, column C i ≠ 0 := by
    by_contra! h
    have z := effective_away (C:=C) Finset.univ (fun x i _ => DFunLike.congr_fun (h i) x)
    have g0 := griesmer C 26 hd
    change g (rank C) 26 ≤ _ at g0
    rw [hk] at g0
    norm_num [g] at z g0
    omega
  obtain ⟨i,hi⟩ := someSite
  have hf : full C := by
    intro j hj
    exact two_sites d26 hk hd (by rintro rfl; exact hi hj) hi (fun x _ => DFunLike.congr_fun hj x)
  refine ⟨hf,?_⟩
  intro i j he
  by_contra h
  exact two_sites d26 hk hd h (hf i) (fun x hx => (DFunLike.congr_fun he x).symm.trans hx)

theorem normalize (d26 : D26) {C : BinaryCode 57} (hk : rank C = 8)
    (hd : HasMinDistanceAtLeast C 26) :
    ∃ E : BinaryCode 57, rank E = 8 ∧ HasMinDistanceAtLeast E 26 ∧
      (∀ x : E, 2 ∣ hammingNorm x.val) ∧ full E ∧ Function.Injective (column E) := by
  obtain ⟨E,hr,he,ev⟩ := make_even (d:=13) C 0 hd (by decide)
  have hk' : rank E = 8 := hr.trans hk
  exact ⟨E,hk',he,ev,projective d26 hk' he⟩

end Binary57
