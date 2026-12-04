import Binary57.WeightedRank
import Binary57.FifteenHighCut
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks PairNormal CutGeometry
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem bad_membership_unsat (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (lo:4≤h) (up:h≤7) (m:D.nConst=2*h+1) (nz:D.markSum≠0)
    (qs:D.qBase D.markSum=0) (b:F)
    (bad:(b=0 ∧ h%2=1 ∧ D.planeMarkMass D.markSum=1) ∨
      (b=1 ∧ h%2=0 ∧ D.planeMarkMass D.markSum=0)) : False := by
  let s:=D.markSum
  obtain ⟨R⟩:=D.mark_cut hk ev br hr s nz qs
  have even:=R.bad_side_even hk hd ev hf br hr h lo up m nz qs b bad
  have bb:b=0→h=7:=by
    intro b0
    have parity:h%2=1:=by rcases bad with x|x; exact x.2.1; exact (one_ne_zero (x.1.symm.trans b0)).elim
    rcases (show h=5 ∨ h=7 by omega) with q|q
    · have at0:=even 0
      rw [b0,show R.map ((0:Word 5),0)=0 from R.map.map_zero,q] at at0
      have e:D.auxG 5 0=1:=by simp [auxG,aConst,qBase,halfBit,rho]; decide
      exact (one_ne_zero (e.symm.trans at0)).elim
    · exact q
  let a:=D.cutOn D.auxD s b
  have div (y:Word 6):2∣a y:=by
    by_cases row:D.quotientPair s y=b
    · have v:a y=D.auxD y:=if_pos row
      rw [v]
      by_cases q:y=0
      · simp [q,auxD]
      · obtain ⟨⟨u,c⟩,e⟩:=R.map.surjective y
        have cb:c=b:=by rw [←e,R.side] at row; exact row
        have f:=even u
        rw [←cb,e] at f
        have eq:((D.auxD y:ℤ):F)=0:=(D.aux_parity hk ev br hr h m y q).trans f
        have k:=congrArg (fun a:F=>(a.val:ℤ)) eq
        rw [ZMod.val_intCast,ZMod.val_zero,Nat.cast_zero] at k
        omega
    · have v:a y=0:=if_neg row
      rw [v]; exact dvd_zero _
  let w (y:Word 6):ℤ:=a y/2
  have a2 (y:Word 6): a y=2*w y:=by have t:=div y; unfold w; omega
  have wn (y:Word 6):0≤w y:=by
    unfold w a cutOn
    split <;> have t:=D.aux_nonnegative hd ev y <;> omega
  have totalA:(∑ y,a y)=8:=by
    have a':=D.wrong_membership_mass hk ev hf br hr h m nz qs b bad
    change (∑ y,a y)=_ at a'
    by_cases k:b=0
    · rw [if_pos k,bb k] at a'
      exact a'.trans (by decide)
    · rwa [if_neg k] at a'
  have totalW:(∑ y,w y)=4:=by
    simp only [a2,←Finset.mul_sum] at totalA
    omega
  have tiny (p:Word 6) (ort:D.quotientPair s p=0) (q:D.qBase p=1):
      D.FT w p=0 := by
    have sym (x y:Word 6):D.quotientPair x y=D.quotientPair y x:=dot_comm _ _
    have pz:p≠0:=by intro e; rw [e,show D.qBase 0=0 by simp [qBase,halfBit]] at q; exact zero_ne_one q
    have ps:p+s≠0:=by
      intro z
      rw [(add_eq_zero_iff_eq _ _).mp z,qs] at q
      exact zero_ne_one q
    have qt:D.qBase (p+s)=1:=by rw [D.base_add ev,q,qs,ort,add_zero,add_zero]
    have pn:p≠s:=by intro e; rw [e,qs] at q; exact zero_ne_one q
    have sn:p+s≠s:=fun e=>pz (add_right_cancel (e.trans (zero_add _).symm))
    have l:=D.aux_ft hk ev br hr h m p
    have r:=D.aux_ft hk ev br hr h m (p+s)
    have g1:D.planeMarkMass p=0:=D.mark_singular hk ev br hi hr empty p q
    have g2:D.planeMarkMass (p+s)=0:=D.mark_singular hk ev br hi hr empty (p+s) qt
    simp only [signedMarks,atom,show D.markSum=s from rfl,if_neg pn,if_neg sn,
      g1,g2,if_neg pz,if_neg ps,pq,q,qt,show sign (1:F)= -1 by decide,mul_zero,add_zero] at l r
    have u:=D.cut_transform D.auxD s b p
    change 2*D.FT a p=_ at u
    have FT2:D.FT a p=2*D.FT w p:=by
      simp only [FT,a2,mul_assoc,←Finset.mul_sum]
    rw [FT2,l,r] at u
    rcases Binary60.Low.bitCases b with k|k
    · rw [bb k,k,show sign (0:F)=1 by decide,one_mul,show rho 7=4 by decide] at u
      omega
    · rw [k,show sign (1:F)= -1 by decide,neg_one_mul] at u
      omega
  have os:R.point∈D.outside s:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,R.pointSingular,R.side 0 1⟩
  obtain ⟨E,es,et,law⟩:=D.fifteen_cut_coordinates hk ev br hr s R.point nz qs os
  let z (i:Fin 5):Word 6:=E (inside (frame5 i) 0)
  have pair (i j:Fin 5) (ne:i≠j):D.qBase (z i+z j)=1 ∧ D.quotientPair s (z i+z j)=0 := by
    change D.qBase (E (inside (frame5 i) 0)+E (inside (frame5 j) 0))=1 ∧
      D.quotientPair s (E (inside (frame5 i) 0)+E (inside (frame5 j) 0))=0
    rw [←map_add,law,←es,D.cutPair_transport ev E law]
    exact (by decide +kernel : ∀ i j:Fin 5,i≠j→q4Model (inside (frame5 i) 0+inside (frame5 j) 0)=1 ∧
      cutPair (cutU 7) (inside (frame5 i) 0+inside (frame5 j) 0)=0) i j ne
  let S:Finset (Word 6):=Finset.univ.filter (fun y=>0<w y)
  have same (f:Word 6→ℤ):
      (∑ y∈S,w y*f y)=∑ y:Word 6,w y*f y := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ not
    have nn:¬0<w y:=fun h=>not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rw [show w y=0 by have t:=wn y; omega,zero_mul]
  have upper:S.card≤4:=by
    have eq:=same (fun _=>1); simp only [mul_one,totalW] at eq
    have u:=Finset.sum_le_sum (s:=S) (fun y hy=>show (1:ℤ)≤w y from (Finset.mem_filter.mp hy).2)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,eq] at u
    omega
  let sig (i:Fin 5) (y:S):ℚ:= D.pk (z i) y.val
  let weight (y:S):ℚ:=w y.val
  have ortho (i j:Fin 5):(∑ y:S,weight y*sig i y*sig j y)=if i=j then (4:ℚ) else 0:=by
    have row (i j:Fin 5): (∑ y:S,weight y*sig i y*sig j y)=D.FT w (z i+z j) := by
      have id (y:S):weight y*sig i y*sig j y=((w y.val*D.pk (z i+z j) y.val:ℤ):ℚ) := by
        simp only [weight,sig,D.pk_add,Int.cast_mul]
        ring
      simp only [id,←Int.cast_sum]
      have hh : (∑ y:S,w y.val*D.pk (z i+z j) y.val) = D.FT w (z i+z j) := by
        rw [Finset.sum_coe_sort S (fun y=>w y*D.pk (z i+z j) y)]
        exact same _
      exact congrArg (fun x:ℤ=>(x:ℚ)) hh
    rw [row]
    by_cases e:i=j
    · subst j
      rw [if_pos rfl,(add_eq_zero_iff_eq _ _).mpr rfl]
      have z0:D.FT w 0=4:=by
        simp only [FT,pk,map_zero,LinearMap.zero_apply,show sign (0:F)=1 by decide,mul_one,totalW]
      rw [z0]
      decide
    · have p:=pair i j e
      rw [if_neg e,tiny _ p.2 p.1,Int.cast_zero]
  have count : Fintype.card (Fin 5) ≤ Fintype.card ↥S :=
    weighted_orthogonal_count sig weight 4 (by decide) ortho
  rw [Fintype.card_fin,Fintype.card_coe] at count
  omega

theorem mark_sum_membership (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (lo:4≤h) (up:h≤7) (m:D.nConst=2*h+1) (nz:D.markSum≠0)
    (qs:D.qBase D.markSum=0) : D.planeMarkMass D.markSum=if h%2=0 then 1 else 0 := by
  have z:=D.mark_mass_indicator hi hr D.markSum
  have o:D.planeMarkMass D.markSum=0 ∨ D.planeMarkMass D.markSum=1:=by split_ifs at z <;> omega
  split
  · rename_i e
    refine o.resolve_left (fun v=>D.bad_membership_unsat hk hd ev hf hi br hr empty h lo up m nz qs 1 (Or.inr ⟨rfl,e,v⟩))
  · rename_i e
    exact o.resolve_right (fun v=>D.bad_membership_unsat hk hd ev hf hi br hr empty h lo up m nz qs 0
      (Or.inl ⟨rfl,by omega,v⟩))
end Binary57.Chart
