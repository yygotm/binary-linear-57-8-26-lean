import Binary57.RootTypes
namespace Binary57.DoublePeak
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 1200000

theorem Layer.root_two {d : V} (D : Layer d) (ne : d≠0) (w : D.width=2)
    (strong : ∀ ξ : V,ξ≠0 → dot d ξ=0 → walsh D.T ξ≠10) :
    (∀ x,D.k x=0 ∨ D.k x=1) ∧ (∀ x,D.k x=1 → smallBit d D.l D.c x=0) ∧ D.Freq=2 := by
  obtain ⟨l,c⟩ : D.l=0 ∧ D.c=0 := by rcases D.width_cases ne with h|h|h|h <;> simp_all
  obtain ⟨k,pos,rem,levels,squares,vals,count,half⟩ := D.flat_stats ne w
  let I := PeakGraph.orth7 d
  let U := Finset.univ.filter (fun ξ : V => walsh D.k ξ≠0)
  let G := I.filter (fun ξ => walsh D.k ξ≠0)
  have m := D.k_mass ne; rw [w] at m
  have mass : (∑ x,D.k x)=4 := by omega
  have w0 : walsh D.k 0=4 := by simpa [walsh,dot,sign] using mass
  have inner (ξ : V) (hx : ξ∈I) (nz : walsh D.k ξ≠0) : walsh D.k ξ= -4 := by
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hx).2
    have h := strong ξ a b; have tr := D.two_transform ne l c ξ; rw [if_pos b] at tr; have := vals ξ; omega
  have sub : (∑ ξ∈I,walsh D.k ξ)= -4*(G.card:ℤ) := by
    have row (ξ) (hx : ξ∈I) : walsh D.k ξ= -4*(if walsh D.k ξ≠0 then 1 else 0) := by
      by_cases e : walsh D.k ξ=0 <;> simp [e]; exact inner _ hx e
    rw [Finset.sum_congr rfl row,←Finset.mul_sum,←Finset.sum_filter]; simp [G]
  have zero : 0∉I := by simp [I,PeakGraph.orth7]
  have E := PeakGraph.orth_sum d ne D.k
  change (∑ ξ∈insert 0 I,walsh D.k ξ)=_ at E; rw [Finset.sum_insert zero,w0,sub] at E
  have groups : U.card=1+G.card+D.Freq := by
    have partition : U=insert 0 (G∪D.active) := by
      ext ξ
      by_cases z : ξ=0
      · subst ξ; simp [U,w0]
      by_cases b : dot d ξ=0
      · simp [U,G,I,PeakGraph.orth7,Layer.active,z,b]
      · have tr := D.two_transform ne l c ξ; rw [if_neg b] at tr
        have iff : walsh D.T ξ≠0 ↔ walsh D.k ξ≠0 := by omega
        simp [U,G,I,PeakGraph.orth7,Layer.active,z,b,iff]
    have nd : Disjoint G D.active := by
      apply Finset.disjoint_left.mpr; intro ξ g act
      exact (Finset.mem_filter.mp act).2.1 ((Finset.mem_filter.mp (Finset.mem_filter.mp g).1).2.2)
    have no : 0∉G∪D.active := by
      intro hit; rcases Finset.mem_union.mp hit with g|a
      · exact zero (Finset.mem_filter.mp g).1
      · exact (Finset.mem_filter.mp a).2.1 (by simp [dot])
    rw [partition,Finset.card_insert_of_notMem no,Finset.card_union_of_disjoint nd]; unfold Layer.Freq; omega
  change (U.card:ℤ)=4*k at count
  have na := D.k_nonneg 0; have nb := D.k_nonneg d
  have k1 : k=1 := by omega
  have fq : D.Freq=2 := by omega
  have both : D.k 0=0 ∧ D.k d=0 := by omega
  refine ⟨k1 ▸ levels,fun x hx => ?_,fq⟩
  have n0 : x≠0 := by rintro rfl; omega
  have nd : x≠d := by rintro rfl; omega
  simp [smallBit,bitValue,spike,atom,n0,nd,l,c,dot]

theorem Layer.local_budget {d : V} (D : Layer d) (ne : d≠0) (top : ∀ x,D.T x≤5) :
    D.Freq≤4 ∧ (D.l≠0 → D.Freq≤1) ∧ (2<D.Freq →
      2≤(Finset.univ.filter (fun x => 4≤D.T x)).card) := by
  rcases D.width_cases ne with h|h|h|h
  · obtain ⟨k,pos,mod,levels,sq,vals,count,half⟩ := D.flat_stats ne h.1
    have m := D.k_mass ne; rw [h.1] at m
    have some : ∃ a,D.k a=k := by by_contra! no; have z (a) := (levels a).resolve_right (no a); simp [z] at m
    obtain ⟨a,ap⟩ := some
    have e := D.parts a; rw [ap] at e
    have b : 0≤smallBit d D.l D.c a := by unfold smallBit; positivity
    have := top a
    have cap : k≤2 := by omega
    refine ⟨by omega,fun n => (n h.2.1).elim,fun big => ?_⟩
    have k2 : k=2 := by omega
    let S := Finset.univ.filter (fun x => D.k x=2)
    have row (x : V) : D.k x=2*(if D.k x=2 then 1 else 0) := by
      rcases levels x with v|v <;> rw [v] <;> simp [k2]
    have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => row x)
    rw [←Finset.mul_sum,←Finset.sum_filter] at total
    change (∑ x,D.k x)=2*(∑ _x∈S,(1:ℤ)) at total
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at total
    have eq : S.card=2 := by omega
    apply le_trans eq.ge
    apply Finset.card_le_card; intro x hx
    have p := D.parts x; rw [(Finset.mem_filter.mp hx).2] at p
    have n : 0≤smallBit d D.l D.c x := by unfold smallBit; positivity
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  · rw [D.nolinear ne h.2.1 h.2.2.1]; simp
  · have e : D.Freq=1 := by rw [Layer.Freq,(D.unique_linear ne h.2).1,Finset.card_singleton]
    rw [e]; simp
  · rw [D.nolinear ne h.2.1 h.2.2.1]; simp

end Binary57.DoublePeak
