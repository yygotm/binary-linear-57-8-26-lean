import Binary57.ModelSupport
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp card_supp bitCases)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem layer_coordinates {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (k r : ℕ) (form : (k=2 ∧ r=4) ∨ (k=3 ∧ r=2) ∨ (k=4 ∧ r=0))
    (hr : Module.finrank F (radical C)=r) :
    ∃ e : M ≃ₗ[F] C,mass (fun x => heightParity (e x).val)%4=(if r=0 then 2 else 0) ∧
      ∀ s : Bool,∀ i j : Fin 8,layerGram (layerBit e (Cost.fieldBit s)) i j=Cost.fieldBit (targetGram k i j) := by
  rcases form with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨e,eq⟩ := coordinates_of_rank (k:=2) (r:=4) hk ev hr
    exact ⟨e,support_model C 2 4 e (model 2 4) ev (even_model 2 4)
      (fun x y => (eq x y).trans (model_dot 2 4 x y).symm) model_weight4 (by decide) rfl⟩
  · obtain ⟨e,eq⟩ := coordinates_of_rank (k:=3) (r:=2) hk ev hr
    exact ⟨e,support_model C 3 2 e (model 3 2) ev (even_model 3 2)
      (fun x y => (eq x y).trans (model_dot 3 2 x y).symm) model_weight6 (by decide) rfl⟩
  · obtain ⟨e,eq⟩ := coordinates_of_rank (k:=4) (r:=0) hk ev hr
    exact ⟨e,support_model C 4 0 e (model 4 0) ev (even_model 4 0)
      (fun x y => (eq x y).trans (model_dot 4 0 x y).symm) model_weight8 (by decide) rfl⟩

theorem card_four {m} (S : Finset (Word m)) (nn : S.Nonempty) (even : 2∣S.card)
    (sum : (∑ x∈S,x)=0) : 4≤S.card := by
  have pos := Finset.card_pos.mpr nn
  by_contra! small
  obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp (show S.card=2 by omega)
  rw [e,Finset.sum_insert (by simpa using ne),Finset.sum_singleton] at sum
  exact ne ((add_eq_zero_iff_eq _ _).mp sum)

theorem gram_set (f : M → F) (i j : Fin 8) :
    layerGram f i j=∑ x∈supp f,x i*x j := by
  simp only [supp,layerGram,Finset.sum_filter]
  apply Finset.sum_congr rfl; intro x _
  rcases bitCases (f x) with bit|bit <;> simp [bit]

theorem rank_four_layer (f : M → F) (d : degreeLE 6 f) (nn : (supp f).Nonempty)
    (zero : ∀ i j,layerGram f i j=0) : 8≤(supp f).card := by
  let S := supp f
  have even := support_even d (by decide)
  have total := support_sum d (by decide)
  have lo := card_four S nn even total
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1<S.card by omega)
  obtain ⟨i,neq⟩ : ∃ i,a i≠b i := by by_contra! h; exact ne (funext h)
  let P := S.filter (fun x => x i≠0)
  let Q := S.filter (fun x => ¬x i≠0)
  have ones (x : M) : (if x i≠0 then (1:F) else 0)=x i := by rcases bitCases (x i) with e|e <;> simp [e]
  have p (x y : M) (j : Fin 8) : (if x i≠0 then y j else 0)=x i*y j := by
    rcases bitCases (x i) with e|e <;> simp [e]
  have ps : (∑ x∈P,x)=0 := by
    funext j; simp only [P,Finset.sum_filter,Finset.sum_apply,Pi.zero_apply]
    have eq := zero i j; rw [gram_set] at eq
    convert eq using 1
    apply Finset.sum_congr rfl; intro x _
    by_cases e : x i≠0 <;> simp [e,←p]
  have pe : 2∣P.card := by
    apply (ZMod.natCast_eq_zero_iff _ 2).mp
    have eq := congrFun total i
    simp only [Finset.sum_apply,Pi.zero_apply] at eq
    change ((S.filter _).card:F)=0
    rw [Finset.card_filter,Nat.cast_sum]
    convert eq using 1
    exact Finset.sum_congr rfl (fun x _ => by rcases bitCases (x i) with h|h <;> simp [h])
  have card := Finset.card_filter_add_card_filter_not (s:=S) (p:=fun x => x i≠0)
  have qs : (∑ x∈Q,x)=0 := by
    have s := Finset.sum_filter_add_sum_filter_not S (fun x : M => x i≠0) (fun x => x)
    change (∑ x∈P,x)+(∑ x∈Q,x)=_ at s
    simpa only [ps,zero_add] using s.trans total
  change P.card+Q.card=S.card at card; change 2∣S.card at even
  have pair : P.Nonempty ∧ Q.Nonempty := by
    by_cases za : a i=0
    · have nb : b i≠0 := fun z => neq (za.trans z.symm)
      exact ⟨⟨b,Finset.mem_filter.mpr ⟨hb,nb⟩⟩,⟨a,Finset.mem_filter.mpr ⟨ha,not_not.mpr za⟩⟩⟩
    · have zb : b i=0 := by
        rcases bitCases (a i) with a0|a1 <;> rcases bitCases (b i) with b0|b1 <;> simp_all
      exact ⟨⟨a,Finset.mem_filter.mpr ⟨ha,za⟩⟩,⟨b,Finset.mem_filter.mpr ⟨hb,not_not.mpr zb⟩⟩⟩
  have := card_four P pair.1 pe ps
  have := card_four Q pair.2 (by omega) qs
  change 8≤S.card; omega

end Binary57.Symplectic
