import Binary57.NineZeroSupport
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open Binary57.LocalPrices Binary57.LocalPrices.EvenAux Binary57.LocalPrices.JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:Data} (M:MassModel D T.height)

theorem no_fixed_nine_zero (V:Verified T) (bit0:∀ x:Fin 64,T.bit 0 x=0)
    (count4:((Finset.univ:Finset (Fin 63)).filter (fun i=>T.heights i.succ=4)).card=9 ∨
      ((Finset.univ:Finset (Fin 63)).filter (fun i=>T.heights i.succ=4)).card=6)
    (qb:∀ x:Word 6,(D.qBase (M.coord x)).val=T.quad x)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9) (top:∀ x:C,wt x.val≤44) : False := by
  obtain ⟨freqs,bits⟩:=all_halves_even M V bit0 qb hk hd ev hf hi br hr empty m top
  let J:Finset (Fin 63):=Finset.univ.filter (fun i=>T.heights i.succ=4)
  let U:Finset (Word 6):=J.image point
  let P:Finset (Word 6):=Finset.univ.erase 0
  let f (x:Word 6):F:=D.ht (M.coord x) 0
  let L (x:Word 6):ℤ:=D.loss (M.coord x) r01+D.loss (M.coord x) r10+D.loss (M.coord x) r11
  have un:U⊆P:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨point_ne i,Finset.mem_univ _⟩
  have ucard:U.card=J.card:=Finset.card_image_of_injective _ (fun i j h=>Fin.ext (by
    have z:=congrArg idx h
    rw [pointIndex,pointIndex] at z
    omega))
  have eq4 (x:Word 6) (nx:x≠0):x∈U ↔ D.layerMass (M.coord x)=4:=by
    constructor
    · intro hx
      obtain ⟨i,h,rfl⟩:=Finset.mem_image.mp hx
      have w:T.heights i.succ=4:=(Finset.mem_filter.mp h).2
      rw [M.off _ (point_ne i),Data.height,point_idx,w]
      rfl
    · intro v
      have xP:x∈P:=Finset.mem_erase.mpr ⟨nx,Finset.mem_univ _⟩
      obtain ⟨i,h⟩:=nonzeroEquiv.surjective ⟨x,xP⟩
      have e:point i=x:=congrArg Subtype.val h
      have w:T.heights i.succ=4:=by
        have hh:=M.off (point i) (point_ne i)
        rw [Data.height,point_idx,e,v] at hh
        exact_mod_cast hh.symm
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩,e⟩
  let F0:=Finset.univ.filter (fun x:Word 6=>f x≠0)
  have card:8≤F0.card:=by
    let E:=M.coord.toEquiv.toEmbedding
    have key:F0.map E=(Binary60.Low.supp (fun x:Word 6=>heightParity (D.word x 0).val)):=by
      ext x
      simp only [F0,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Binary60.Low.mem_supp]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro h
        refine ⟨M.coord.symm x,?_,M.coord.apply_symm_apply x⟩
        change (D.ht (M.coord (M.coord.symm x)) 0:F)≠0
        rw [M.coord.apply_symm_apply]
        exact h
    have le:=height_on_six D ev hr
    rwa [←key,Finset.card_map] at le
  have oddrow (x:Word 6) (hx:x∈F0) (nx:x≠0):x∈U ∧ L x=12:=by
    have b:=high_fibre_test M V qb hk hd ev hi br hr empty m bits x nx (Finset.mem_filter.mp hx).2
    exact ⟨(eq4 x nx).mpr b.1,b.2⟩
  have sub:F0.erase 0⊆U:=fun x hx=>(oddrow x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1).1
  have lowU:7≤U.card:=by
    have e:=Finset.card_le_card sub
    by_cases z:(0:Word 6)∈F0
    · have w:=Finset.card_erase_add_one z
      omega
    · rw [Finset.erase_eq_of_notMem z] at e
      omega
  have size:U.card=9:=by
    rw [ucard]
    change J.card=9 ∨ J.card=6 at count4
    exact count4.resolve_right (by rw [ucard] at lowU; omega)
  obtain ⟨y,hy⟩:(F0.erase 0).Nonempty:=by
    by_contra! e
    by_cases z:(0:Word 6)∈F0
    · have q:=Finset.card_erase_add_one z
      rw [e,Finset.card_empty] at q
      omega
    · rw [Finset.erase_eq_of_notMem z] at e
      rw [e,Finset.card_empty] at card
      omega
  have ny:y≠0:=(Finset.mem_erase.mp hy).1
  obtain ⟨uy,by12⟩:=oddrow y (Finset.mem_erase.mp hy).2 ny
  have row (x:Word 6) (hx:x∈U):8≤L x:=by
    have nx:x≠0:=(Finset.mem_erase.mp (un hx)).1
    have w:D.layerMass (M.coord x)=4:=(eq4 x nx).mp hx
    have cap (r:Word 2):D.ht (M.coord x) r≤3:=by
      have nz:D.word (M.coord x) r≠0:=fun e=>nx (M.coord.map_eq_zero_iff.mp
        (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e)))
      obtain ⟨j,on⟩:=active_bit nz
      have a:=D.total_product_at hk ev hf hi br hr empty (M.coord x) (M.coord.map_ne_zero_iff.mpr nx) r j on
      have b:=product_nonneg hd ev (D.word (M.coord x) r) j on
      have q:(D.qBase (M.coord x)).val≤1:=Nat.le_of_lt_succ (ZMod.val_lt _)
      rw [w] at a
      omega
    have p (ξ:Word 2) (ne:ξ≠0):(D.halfMass (M.coord x) ξ:F)=0:=by
      rcases ((by decide : ∀ ξ:Word 2,ξ=0 ∨ ξ=r01 ∨ ξ=r10 ∨ ξ=r11) ξ) with e|e|e|e
      · exact (ne e).elim
      · rw [e]; exact bits 0 x
      · rw [e]; exact bits 1 x
      · rw [e]; exact bits 2 x
    exact high_extra (M:=M) hd ev x nx ((M.off x nx).symm.trans w) cap p
  have high:76≤∑ x∈U,L x:=by
    have ll:(∑ _x∈U.erase y,(8:ℤ))≤∑ x∈U.erase y,L x:=
      Finset.sum_le_sum (fun x hx=>row x (Finset.mem_erase.mp hx).2)
    have e:=Finset.sum_erase_add U L uy
    rw [by12] at e
    have a:=Finset.card_erase_add_one uy
    rw [size] at a
    simp only [Finset.sum_const,nsmul_eq_mul] at ll
    omega
  have nonneg (x:Word 6) (hx:x∈P):0≤L x:=by
    have nx:M.coord x≠0:=M.coord.map_ne_zero_iff.mpr (Finset.mem_erase.mp hx).1
    have e (r:Word 2):0≤D.loss (M.coord x) r:=by
      have h:=D.half_bounds hd ev _ nx r
      unfold loss
      exact mul_nonneg h.1 (sub_nonneg.mpr h.2)
    exact add_nonneg (add_nonneg (e r01) (e r10)) (e r11)
  have le:=Finset.sum_le_sum_of_subset_of_nonneg (f:=L) un (fun x hx _=>nonneg x hx)
  have total (i:Fin 3):(∑ x∈P,D.loss (M.coord x) (threeDirections i))=24:=by
    have h:=loss_budget_nine M V hk ev hi (by omega) (threeDirections i)
      ((by decide : ∀ i:Fin 3,threeDirections i≠0) i) (Or.inr (Or.inl (freqs i)))
    rw [freqs i] at h
    exact h
  have e0:(∑ x∈P,D.loss (M.coord x) r01)=24:=total 0
  have e1:(∑ x∈P,D.loss (M.coord x) r10)=24:=total 1
  have e2:(∑ x∈P,D.loss (M.coord x) r11)=24:=total 2
  have budget:(∑ x∈P,L x)=72:=by
    simp only [L,Finset.sum_add_distrib,e0,e1,e2]
    decide
  rw [budget] at le
  omega

end Binary57.NineZero
