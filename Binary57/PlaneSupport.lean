import Binary57.LargeSupport
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp bitCases)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

 

theorem gram6_plane (f : M → F) (deg : degreeLE 6 f)
    (matrix : ∀ i j,layerGram f i j=Cost.fieldBit (targetGram 3 i j))
    (eq : (supp f).card=4) :
    ∃ a : M, supp f=Finset.univ.filter (fun x => ∀ i : Fin 8,i.val<6 → x i=a i) := by
  let S := supp f
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<S.card by change 0<(supp f).card; omega)
  refine ⟨a,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro b hb
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,fun i lo => ?_⟩
    by_contra ne
    let P := S.filter (fun x => x i≠0)
    let N := S.filter (fun x => ¬x i≠0)
    have ps : (∑ x∈P,x)=0 := by
      funext j
      have e := matrix i j; rw [gram_set] at e
      have z : targetGram 3 i j=false := by exact (by decide : ∀ i j : Fin 8,i.val<6 → targetGram 3 i j=false) i j lo
      rw [z] at e
      change (∑ x∈S,x i*x j)=0 at e
      simp only [P,Finset.sum_apply,Finset.sum_filter,Pi.zero_apply]
      convert e using 1; exact Finset.sum_congr rfl (fun x _ => by rcases bitCases (x i) with h|h <;> simp [h])
    have size : 2∣P.card := by
      apply (ZMod.natCast_eq_zero_iff _ 2).mp
      have e := congrFun (support_sum deg (by decide)) i
      simp only [Finset.sum_apply,Pi.zero_apply] at e
      rw [show P.card=∑ x∈S,if x i≠0 then 1 else 0 from Finset.card_filter _ _,Nat.cast_sum]
      convert e using 1; exact Finset.sum_congr rfl (fun x _ => by rcases bitCases (x i) with h|h <;> simp [h])
    have ct := Finset.card_filter_add_card_filter_not (s:=S) (p:=fun x => x i≠0)
    change P.card+N.card=S.card at ct
    have diff : P.Nonempty ∧ N.Nonempty := by
      rcases bitCases (a i) with aa|aa <;> rcases bitCases (b i) with bb|bb
      · exact (ne (bb.trans aa.symm)).elim
      · exact ⟨⟨b,Finset.mem_filter.mpr ⟨hb,by simp [bb]⟩⟩,⟨a,Finset.mem_filter.mpr ⟨ha,by simp [aa]⟩⟩⟩
      · exact ⟨⟨a,Finset.mem_filter.mpr ⟨ha,by simp [aa]⟩⟩,⟨b,Finset.mem_filter.mpr ⟨hb,by simp [bb]⟩⟩⟩
      · exact (ne (bb.trans aa.symm)).elim
    have lower := card_four P diff.1 size ps
    have pos := Finset.card_pos.mpr diff.2
    change S.card=4 at eq; omega
  · rw [eq]
    let U := Finset.univ.filter (fun x : M => ∀ i : Fin 8,i.val<6 → x i=a i)
    let last (x : U) : Word 2 := ![x.val 6,x.val 7]
    have inj : Function.Injective last := by
      intro x y e; apply Subtype.ext; funext i
      have val (n : Fin 8) (h : n.val<6) := ((Finset.mem_filter.mp x.property).2 n h).trans ((Finset.mem_filter.mp y.property).2 n h).symm
      fin_cases i <;> first | exact val _ (by decide) | exact congrFun e 0 | exact congrFun e 1
    have cap := Fintype.card_le_of_injective last inj
    exact (Fintype.card_coe U ▸ cap : U.card≤4)

end Binary57.Symplectic
