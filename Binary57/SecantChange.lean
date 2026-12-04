import Binary57.SecantSpectrum
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def secantFrame (a d:Word 6):=(D.sectionZeros a d).erase 0
noncomputable def added (a d t:Word 6):=∑ x∈D.secantFrame a d,(D.quotientPair (a+d+x) t).val

theorem zero_in_section (a d:Word 6) : 0∈D.sectionZeros a d:=by
  apply Finset.mem_filter.mpr; refine ⟨?_,map_zero _⟩
  apply Finset.mem_filter.mpr; refine ⟨?_,map_zero _⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [qBase,halfBit]⟩
theorem frame_size (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (ell:delta C=112) (a d:Word 6) (qa:D.qBase a=0) (qd:D.qBase d=0) (ad:D.quotientPair a d=1) :
    (D.secantFrame a d).card=5 := by
  have h:=Finset.card_erase_add_one (D.zero_in_section a d); have z:=D.secant_size hk ev hr ell a d qa qd ad
  unfold secantFrame; omega

theorem added_sign (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (ell:delta C=112) (a d:Word 6) (qa:D.qBase a=0) (qd:D.qBase d=0) (ad:D.quotientPair a d=1)
    (t:Word 6) : 2*(D.added a d t:ℤ)=5-sign (D.quotientPair a t+D.quotientPair d t)*((∑ x∈D.sectionZeros a d,D.pk t x)-1) := by
  have row (x:Word 6) : 2*((D.quotientPair (a+d+x) t).val:ℤ)=1-sign (D.quotientPair a t+D.quotientPair d t)*D.pk t x := by
    simp only [pk,map_add,LinearMap.add_apply]
    rw [show D.quotientPair x t=D.quotientPair t x from dot_comm _ _]
    exact (by decide : ∀ a b c:F,2*((a+b+c).val:ℤ)=1-sign (a+b)*sign c) _ _ _
  have h:=Finset.sum_congr (s₁:=D.secantFrame a d) rfl (fun x _=>row x)
  simp only [←Finset.mul_sum,←Nat.cast_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,D.frame_size hk ev hr ell a d qa qd ad] at h
  have cut:=Finset.sum_erase_add (D.sectionZeros a d) (D.pk t) (D.zero_in_section a d)
  change (∑ x∈D.secantFrame a d,D.pk t x)+D.pk t 0=_ at cut
  rw [show D.pk t 0=1 by simp [pk,sign]] at cut
  rw [←cut,add_sub_cancel_right]; exact h

theorem secant_increment (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (ell:delta C=112) (a d:Word 6) (qa:D.qBase a=0) (qd:D.qBase d=0) (ad:D.quotientPair a d=1)
    (t:Word 6) (nn:t≠a+d) :
    (D.quotientPair a t).val+(D.quotientPair d t).val+2*(D.qBase t).val≤D.added a d t := by
  have sym (x y:Word 6) : D.quotientPair x y=D.quotientPair y x:=dot_comm _ _
  have alt (x:Word 6) : D.quotientPair x x=0:=alternating ev _
  have orth (x) (m:x∈D.secantFrame a d) : D.quotientPair x a=0 ∧ D.quotientPair x d=0 := by
    obtain ⟨e,v⟩:=Finset.mem_filter.mp (Finset.mem_erase.mp m).2
    exact ⟨(sym x a).trans (Finset.mem_filter.mp e).2,(sym x d).trans v⟩
  have hit (t:Word 6) (one:∀ x∈D.secantFrame a d,D.quotientPair (a+d+x) t=1) : D.added a d t=5 := by
    unfold added; rw [show (∑ x∈D.secantFrame a d,(D.quotientPair (a+d+x) t).val)=∑ _x∈D.secantFrame a d,(1:ℕ) from Finset.sum_congr rfl (fun x hx=>by rw [one x hx]; decide)]
    simp [D.frame_size hk ev hr ell a d qa qd ad]
  by_cases tz:t=0
  · subst t; simp [qBase,halfBit]
  by_cases ta:t=a
  · subst t; have h:=hit a (fun x hx=>by simp only [map_add,LinearMap.add_apply,alt,sym d a,ad,(orth x hx).1,zero_add,add_zero])
    rw [h,qa,alt,sym d a,ad]; decide
  by_cases td:t=d
  · subst t; have h:=hit d (fun x hx=>by simp only [map_add,LinearMap.add_apply,ad,alt,(orth x hx).2,add_zero])
    rw [h,qd,alt,ad]; decide
  have d0:t+d+a≠0:=by
    intro h; have eq:= (add_eq_zero_iff_eq _ _).mp h
    apply nn; rw [←eq,add_assoc,show d+d=0 from funext (fun i=>CharTwo.add_self_eq_zero (d i)),add_zero]
  have h:=D.secant_transform hk ev hr ell a d t
  have k:=D.added_sign hk ev hr ell a d qa qd ad t
  simp only [sg,if_neg tz,if_neg (fun h=>ta ((add_eq_zero_iff_eq _ _).mp h)),if_neg (fun h=>td ((add_eq_zero_iff_eq _ _).mp h)),if_neg d0,zero_sub,pq] at h
  rw [D.base_add ev (t+d) a,D.base_add ev t a,D.base_add ev t d,qa,qd,map_add,ad] at h
  have tab := (by decide : ∀ q a d:F,
    2*((a.val+d.val+2*q.val:ℕ):ℤ)≤5-sign (a+d)*(-(sign q+sign (q+a)+sign (q+d)+sign (q+d+(a+1)))-1))
  have expr : (∑ x∈D.sectionZeros a d,D.pk t x)= -(sign (D.qBase t)+sign (D.qBase t+D.quotientPair a t)+sign (D.qBase t+D.quotientPair d t)+sign (D.qBase t+D.quotientPair d t+(D.quotientPair a t+1))) := by
    simp only [add_zero] at h; linarith
  rw [expr] at k
  have le:=tab (D.qBase t) (D.quotientPair a t) (D.quotientPair d t); omega
end Binary57.Chart
