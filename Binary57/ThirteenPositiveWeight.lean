import Binary57.ThirteenPositiveRows
namespace Binary57.EightOdd.FortyChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped Classical BigOperators
set_option maxHeartbeats 1500000

variable {C:BinaryCode 57} {D:Chart C 6 2} (H:FortyChart D)

noncomputable def positiveTotal : ℤ :=
  ∑ x∈H.positive,(modelWeight x:ℤ)

theorem positive_total (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=13)
    (s:D.markSum=0) (w:mass (D.auxG 6)=40) :
    H.positiveTotal=14 ∨ H.positiveTotal=18 := by
  obtain ⟨j,h⟩:=H.positive_bit_count hk ev hf br hr m s w
  unfold positiveTotal modelWeight wt
  have row (x:Word 6):(hammingNorm (blockEmbed x):ℤ)=∑ i:Fin 8,((blockEmbed x i).val:ℤ):=by
    rw [norm_eq_sum,Nat.cast_sum]
  simp only [row]
  rw [Finset.sum_comm]
  let f (i:Fin 8):ℤ:=∑ x∈H.positive,((blockEmbed x i).val:ℤ)
  change (∑ i:Fin 8,f i)=14 ∨ (∑ i:Fin 8,f i)=18
  have eq:=Finset.sum_erase_add (Finset.univ:Finset (Fin 8)) f (Finset.mem_univ j)
  have term : ∑ i∈Finset.univ.erase j,f i=14:=by
    have row (i:Fin 8) (mi:i∈Finset.univ.erase j):f i=2:=by
      have r:=h i
      dsimp only at r
      rw [if_neg (Finset.mem_erase.mp mi).1] at r
      exact r
    rw [Finset.sum_congr rfl row,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ,Fintype.card_fin]
    decide
  rw [term] at eq
  have same:=h j
  dsimp only at same
  rw [if_pos rfl] at same
  change f j=0 ∨ f j=4 at same
  omega

theorem positive_admissible (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=13)
    (s:D.markSum=0) (w:mass (D.auxG 6)=40) :
    H.m≠4 ∧ (∀ x∈H.positive,modelWeight x=2 ∨ modelWeight x=4) := by
  obtain ⟨a,b,c,d,sep,n,k,eq⟩:=H.positive_triangles
  have six:H.positive.card=6:=by rw [eq,Finset.card_union_of_disjoint sep,n,k]
  have nz:0∉H.positive:=by
    intro h
    obtain ⟨t,e,q⟩:=(H.in_positive 0).mp h
    have a:t=0:=Subtype.ext (e.symm.trans H.E.map_zero)
    rw [a,H.q0] at q
    exact zero_ne_one q
  have inside:H.positive⊆modelLayer H.m:=by
    intro x hx
    obtain ⟨t,e,_⟩:=(H.in_positive x).mp hx
    have z:H.E x∈H.L:=e ▸ t.property
    simpa only [modelLayer,Finset.mem_filter,Finset.mem_univ,true_and,inModel,decide_eq_true_eq] using (H.checks x).mp z
  have e:=H.positive_total hk ev hf br hr m s w
  have tot:(∑ x∈H.positive,modelWeight x)=14 ∨ (∑ x∈H.positive,modelWeight x)=18:=by
    simp only [positiveTotal,←Nat.cast_sum] at e
    rcases e with e|e
    · left; exact_mod_cast e
    · right; exact_mod_cast e
  exact positive_rows_weights H.m H.positive six nz inside H.positive_contains_twos tot

 

theorem positive_mark_eval (x:Word 6) (nx:x≠0) :
    let a:ℤ:=if fixedCheck H.m x then (if x∈H.positive then 8 else 16) else 12
    8*D.planeMarkMass (H.E x) =
      2*(modelWeight x:ℤ)-a+8-4*((chartBit H.m x).val:ℤ) := by
  dsimp only
  rw [←H.model_eval_weight,←H.q]
  by_cases xx:H.E x∈H.L
  · have check:fixedCheck H.m x:=(H.checks x).mp xx
    let p:H.L:=⟨H.E x,xx⟩
    have i:=H.inL p (fun e=>nx (H.E.map_eq_zero_iff.mp e))
    change (wt (H.T.eval (H.E x)):ℤ)=4-4*(H.Q p).val+
      2*((D.qBase (H.E x)).val:ℤ)+4*D.planeMarkMass (H.E x) at i
    have q:(x∈H.positive)↔H.Q p=1:=by
      rw [H.in_positive]
      refine ⟨?_,fun h=>⟨p,rfl,h⟩⟩
      rintro ⟨t,e,q⟩
      exact (Subtype.ext e : p=t).symm ▸ q
    rw [if_pos check]
    rcases Binary60.Low.bitCases (H.Q p) with b0|b1
    · have no:x∉H.positive:=fun h=>zero_ne_one (b0.symm.trans (q.mp h))
      rw [b0,ZMod.val_zero,Nat.cast_zero] at i
      rw [if_neg no]
      linarith only [i]
    · rw [b1,ZMod.val_one,Nat.cast_one] at i
      rw [if_pos (q.mpr b1)]
      linarith only [i]
  · rw [if_neg (fun h=>xx ((H.checks x).mpr h))]
    linarith only [H.outL (H.E x) xx]

end Binary57.EightOdd.FortyChart
