import Binary57.NineZeroThreeLoss
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open Binary57.LocalPrices Binary57.LocalPrices.EvenAux Binary57.LocalPrices.JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

private theorem order_three (a b c:ℕ)
    (ha:a=20 ∨ a=16 ∨ a=12) (hb:b=20 ∨ b=16 ∨ b=12) (hc:c=20 ∨ c=16 ∨ c=12)
    (s:a+b+c=48) (p:a=20 ∨ b=20 ∨ c=20) :
    (a=20 ∧ b=16 ∧ c=12) ∨ (a=20 ∧ c=16 ∧ b=12) ∨
    (b=20 ∧ a=16 ∧ c=12) ∨ (b=20 ∧ c=16 ∧ a=12) ∨
    (c=20 ∧ a=16 ∧ b=12) ∨ (c=20 ∧ b=16 ∧ a=12) := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl
  all_goals first | decide | omega

private theorem reindex_sizes (n:Fin 3→ℕ) (P:List.Perm [n 0,n 1,n 2] [20,16,12]):
    ∃ g:Fin 3≃Fin 3,n (g 0)=20 ∧ n (g 1)=16 ∧ n (g 2)=12 := by
  have m (x:Fin 3):n x=20 ∨ n x=16 ∨ n x=12:=by
    have h:n x∈[n 0,n 1,n 2]:=by fin_cases x <;> simp
    simpa using P.mem_iff.mp h
  have sum:n 0+n 1+n 2=48:=by
    have e:=P.sum_eq
    simp only [List.sum_cons,List.sum_nil,add_zero,←add_assoc] at e
    exact e
  have t:20∈[n 0,n 1,n 2]:=P.mem_iff.mpr (by simp)
  have contains20:n 0=20 ∨ n 1=20 ∨ n 2=20:=by simpa [eq_comm] using t
  have z:=order_three (n 0) (n 1) (n 2) (m 0) (m 1) (m 2) sum contains20
  rcases z with z|z|z|z|z|z
  · exact ⟨Equiv.refl _,z⟩
  · exact ⟨Equiv.swap 1 2,z⟩
  · exact ⟨Equiv.swap 0 1,z⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2),z⟩
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1),z⟩
  · exact ⟨Equiv.swap 0 2,z⟩

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:Data} (M:MassModel D T.height)

theorem all_halves_even (V:Verified T) (bit0:∀ x:Fin 64,T.bit 0 x=0)
    (qb:∀ x:Word 6,(D.qBase (M.coord x)).val=T.quad x)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9) (top:∀ x:C,wt x.val≤44) :
    (∀ i:Fin 3,freq (D:=D) (threeDirections i)=16) ∧
      ∀ i:Fin 3,∀ x:Word 6,hbit M (threeDirections i) x=0 := by
  let d:Fin 3→Word 2:=threeDirections
  let n (i:Fin 3):ℕ:=freq (D:=D) (d i)
  have dn (i:Fin 3):d i≠0:=(by decide : ∀ i:Fin 3,threeDirections i≠0) i
  have sizes:List.Perm [n 0,n 1,n 2] [20,16,12] ∨ List.Perm [n 0,n 1,n 2] [16,16,16]:=
    (D.large_frequency hk hd ev hf hi br hr empty (by omega)).1 m
  have decide_size (P:List.Perm [n 0,n 1,n 2] [16,16,16]) (i:Fin 3):n i=16:=by
    have h:n i∈[n 0,n 1,n 2]:=by fin_cases i <;> simp
    simpa using P.mem_iff.mp h
  have gather (g:Fin 3≃Fin 3) (all:∀ i,n (g i)=20 ∨ n (g i)=16 ∨ n (g i)=12):
      ∃ a b:Fin 32,
      (∀ x:Fin 64,(hbit M (d (g 0)) (pt x.val)).val=T.bit a x) ∧
      (∀ x:Fin 64,(hbit M (d (g 1)) (pt x.val)).val=T.bit b x) ∧
      (∀ x:Fin 64,(hbit M (d (g 2)) (pt x.val)).val=T.bit (plus5 a b) x) ∧
      feasible T (n (g 0)) a ∧ feasible T (n (g 1)) b ∧ feasible T (n (g 2)) (plus5 a b) ∧
      (fixedCost T a b (plus5 a b):ℤ)≤
        (nineBudget (n (g 0)):ℤ)+nineBudget (n (g 1))+nineBudget (n (g 2)) := by
    obtain ⟨a,A,pa⟩:=scalar_fit_nine M V hk hd ev hi (by omega) m (d (g 0)) (dn _) (all 0)
    obtain ⟨b,B,pb⟩:=scalar_fit_nine M V hk hd ev hi (by omega) m (d (g 1)) (dn _) (all 1)
    have C0 (x:Fin 64):(hbit M (d (g 2)) (pt x.val)).val=T.bit (plus5 a b) x:=by
      rw [←nine_three_bits M g (pt x.val),bit_add,←A,←B]
      exact (by decide : ∀ x y:F,(x+y).val=(x.val+y.val)%2) _ _
    obtain ⟨c,C',pc⟩:=scalar_fit_nine M V hk hd ev hi (by omega) m (d (g 2)) (dn _) (all 2)
    have cEq (x:Fin 64):T.bit c x=T.bit (plus5 a b) x:=(C' x).symm.trans (C0 x)
    have pe:feasible T (n (g 2)) (plus5 a b):=by
      simpa only [feasible,baseCost,allZeros,←cEq] using pc
    let coeff:Fin 3→Fin 32:=![a,b,plus5 a b]
    have fit (i:Fin 3) (x:Fin 64):
        (hbit M (d (g i)) (pt x.val)).val=T.bit (coeff i) x:=by
      fin_cases i
      · exact A x
      · exact B x
      · exact C0 x
    have bnd:=nine_three_loss M V g coeff fit qb hk hd ev hf hi br hr empty m top
    have row (i:Fin 3):(∑ x∈Finset.univ.erase 0,D.loss (M.coord x) (d (g i)))=
        (nineBudget (n (g i)):ℤ):=
      loss_budget_nine M V hk ev hi (by omega) (d (g i)) (dn _) (all i)
    rw [Fin.sum_univ_three] at bnd
    change (fixedCost T a b (plus5 a b):ℤ)≤
      (∑ x∈Finset.univ.erase 0,D.loss (M.coord x) (d (g 0)))+
      (∑ x∈Finset.univ.erase 0,D.loss (M.coord x) (d (g 1)))+
      (∑ x∈Finset.univ.erase 0,D.loss (M.coord x) (d (g 2))) at bnd
    rw [row 0,row 1,row 2] at bnd
    exact ⟨a,b,A,B,C0,pa,pb,pe,bnd⟩
  rcases sizes with mixed|eqs
  · obtain ⟨g,a,b,c⟩:=reindex_sizes n mixed
    have all (i:Fin 3):n (g i)=20 ∨ n (g i)=16 ∨ n (g i)=12:=by
      fin_cases i
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr c)
    obtain ⟨A,B,_,_,_,p,q,r,h⟩:=gather g all
    rw [a] at p
    rw [b] at q
    rw [c] at r
    rw [a,b,c] at h
    have contr:74<fixedCost T A B (plus5 A B):=(V.price A B).1 p q r
    have v:(74:ℤ)<(fixedCost T A B (plus5 A B):ℤ):=by exact_mod_cast contr
    have u:(fixedCost T A B (plus5 A B):ℤ)≤74:=h
    exact (not_lt_of_ge u v).elim
  · have n16:=decide_size eqs
    refine ⟨n16,?_⟩
    obtain ⟨a,b,A,B,C0,p,q,r,h⟩:=gather (Equiv.refl _) (fun i=>Or.inr (Or.inl (n16 i)))
    change feasible T (n 0) a at p
    change feasible T (n 1) b at q
    change feasible T (n 2) (plus5 a b) at r
    rw [n16 0] at p
    rw [n16 1] at q
    rw [n16 2] at r
    change (fixedCost T a b (plus5 a b):ℤ)≤
      (nineBudget (n 0):ℤ)+nineBudget (n 1)+nineBudget (n 2) at h
    rw [n16 0,n16 1,n16 2] at h
    have bnd:fixedCost T a b (plus5 a b)≤72:=by
      have c:(fixedCost T a b (plus5 a b):ℤ)≤72:=h
      exact_mod_cast c
    obtain ⟨ha,hb⟩:=(V.price a b).2 p q r bnd
    subst a
    subst b
    intro i x
    let k:=idxFin x
    have ptc:pt k.val=x:=pt_idx x
    apply (ZMod.val_eq_zero _).mp
    rw [←ptc]
    fin_cases i
    · exact (A k).trans (bit0 k)
    · exact (B k).trans (bit0 k)
    · exact (C0 k).trans (by rw [show plus5 0 0=0 by decide,bit0])

end Binary57.NineZero
