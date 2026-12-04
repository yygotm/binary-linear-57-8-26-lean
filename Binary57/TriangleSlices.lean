import Binary57.TriangleMean
namespace Binary57.Triangle
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (A:Triangle C)

abbrev disjoint (a b:Word 3) := ∀ i,a i=1 → b i=0

theorem partial_period (x:C) (u:Word 3) (ok:disjoint u (A.bits x)) :
    heightParity (x+A.U u).val=heightParity x.val := by
  have subperiod (s:Finset (Fin 3)) :
      heightParity (x+A.U (∑ i∈s,u i • Isotropic.unit 3 i)).val=heightParity x.val := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s h ih =>
      rw [Finset.sum_insert h,map_add,add_comm (A.U (u i • _)),←add_assoc]
      let t := ∑ j∈s,u j • Isotropic.unit 3 j
      rcases Binary60.Low.bitCases (u i) with b|b
      · rw [b,zero_smul,map_zero,add_zero]; exact ih
      · have zero : (x+A.U t).val (A.pt i)=0 := by
          change x.val (A.pt i)+(A.U t).val (A.pt i)=0
          rw [show x.val (A.pt i)=0 from ok i b,show (A.U t).val (A.pt i)=0 from congrFun (A.U_bits t) i,add_zero]
        rw [b,one_smul,A.U_unit]; exact ((A.good i).2 _ zero).trans ih
  have h := subperiod Finset.univ; rwa [Isotropic.decompose] at h

theorem bitshift (x:C) (u:Word 3) : A.bits (x+A.U u)=A.bits x := by
  funext i; change x.val (A.pt i)+(A.U u).val (A.pt i)=_
  rw [show (A.U u).val (A.pt i)=0 from congrFun (A.U_bits u) i,add_zero]; rfl

theorem qshift (ev : ∀ x:C,2∣wt x.val) (x:C) (u:Word 3) :
    halfBit (x+A.U u).val=halfBit x.val+(∑ i,u i)+dot (A.bits x) u := by
  have h := Isotropic.eval_total (polarMap C) A.U (fun a b => dot_comm _ _) x u
  rw [A.form_eval] at h
  change dot (A.U u).val x.val=dot (A.bits x) u at h
  rw [halfBit_add ev,A.q_U ev,dot_comm x.val,h]

theorem height_sum (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hi : Function.Injective (column C)) (x:C) (b:A.bits x≠fun _ => 1) :
    (∑ u:Word 3,height (x+A.U u).val)=2*(wt (A.bits x):ℤ) := by
  have q := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => four_height (ev (x+A.U u)))
  change (∑ u:Word 3,4*height (x+A.U u).val)=∑ u:Word 3,((wt (x+A.U u).val:ℤ)-28+2*((halfBit (x+A.U u).val).val:ℤ)) at q
  simp_rw [A.qshift ev] at q
  have bal : (∑ u:Word 3,((halfBit x.val+(∑ i,u i)+dot (A.bits x) u).val:ℤ))=4 :=
    (by decide +kernel : ∀ (b:Word 3) (q:F),b≠(fun _ => 1) → (∑ u:Word 3,((q+(∑ i,u i)+dot b u).val:ℤ))=4) _ _ b
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Word 3)=8 by decide,nsmul_eq_mul,Nat.cast_ofNat,bal,A.mean hd ev hi] at q
  omega

theorem zero_slice (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hi : Function.Injective (column C)) (x:C) (zero:A.bits x=0) (out:x∉A.U.range) : heightParity x.val=0 := by
  have s := A.height_sum hd ev hi x (by rw [zero]; decide)
  rw [zero,show wt (0:Word 3)=0 by rfl] at s
  have lo (u:Word 3) : 0≤height (x+A.U u).val := Chart.height_nonneg_word hd ev _ (fun z =>
    out ⟨u,Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val z)).symm⟩)
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => lo u)).mp (show (∑ u:Word 3,height (x+A.U u).val)=0 by omega)
  have n := h 0 (Finset.mem_univ _); rw [map_zero,add_zero] at n
  rw [heightParity,n,Int.cast_zero]

theorem one_slice (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hi : Function.Injective (column C)) (x:C) (w:wt (A.bits x)=1) : heightParity x.val=0 := by
  have b := A.bits x
  have nr : A.bits x≠(fun _ => 1) := by intro e; rw [e] at w; revert w; decide
  have s := A.height_sum hd ev hi x nr; rw [w] at s
  have low (u:Word 3) : 0≤height (x+A.U u).val := Chart.height_nonneg_word hd ev _ (fun e => by
    have v := A.bitshift x u; rw [e] at v
    rw [←v] at w; change wt (0:Word 3)=1 at w; contradiction)
  by_contra fg
  let H := Finset.univ.filter (fun u:Word 3 => disjoint u (A.bits x))
  have card : H.card=4 := by
    change (Finset.univ.filter (fun u:Word 3 => disjoint u (A.bits x))).card=4
    exact (by decide +kernel : ∀ b:Word 3,wt b=1 → (Finset.univ.filter (fun u:Word 3 => disjoint u b)).card=4) _ w
  have pos (u) (m:u∈H) : 1≤height (x+A.U u).val := by
    have e := A.partial_period x u (Finset.mem_filter.mp m).2
    have nn := low u; by_contra! h; have z : height (x+A.U u).val=0 := by omega
    exact fg (e.symm.trans (by rw [heightParity,z,Int.cast_zero]))
  have a := Finset.sum_le_sum (s:=H) pos
  have m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) (fun u _ _ => low u)
  simp only [Finset.sum_const,card,nsmul_eq_mul,mul_one] at a; omega

end Binary57.Triangle
