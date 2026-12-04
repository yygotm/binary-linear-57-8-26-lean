import Binary57.SixSingFrame
namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation NineQuotient28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2480000

instance (x:Word 6):Decidable (x∈evenCuts):=decidable_of_iff
    (dot x firstPair=0 ∧ dot x 1=0) (by
      rw [evenCuts,LinearMap.mem_ker]
      change _ ↔ (dot x firstPair,dot x 1)=(0,0)
      exact iff_of_eq (Prod.mk.injEq _ _ _ _).symm)

private theorem localCount : ∀ x:Word 6,∀ q:F,
    (∑ p:Word 2,if hyper p+q=0 ∧ 4≤wt (x+p 1 • referenceSix) then (1:ℤ) else 0)=
      (if 4≤wt (x+referenceSix) then 1 else 0)+
        2*(if q=0∧4≤wt x then 1 else 0):=by decide +kernel

private theorem outside_count : ((Finset.univ:Finset (Word 6)).filter
    (fun y=>y∈evenCuts ∧ 4≤wt (y+referenceSix))).card=8:=by decide +kernel

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixSingRankFive D T)

private theorem shift_count (ev:∀ x:C,2∣wt x.val) (par:∀ x,2∣wt (T.eval x)):
    ((Finset.univ:Finset (Word 4)).filter (fun w=>4≤wt (H.evalSection w+referenceSix))).card=8:=by
  let J:=H.evalSection
  have j (x:Word 4):J x∈evenCuts:=by rw [←H.section_range ev par]; exact ⟨x,rfl⟩
  let A:Finset (Word 4):=Finset.univ.filter (fun w=>4≤wt (J w+referenceSix))
  let f:Word 4↪Word 6:=⟨J,H.section_injective⟩
  have e:A.map f=Finset.univ.filter (fun y=>y∈evenCuts ∧ 4≤wt (y+referenceSix)):=by
    ext w
    simp only [A,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨s,h,rfl⟩
      exact ⟨j s,h⟩
    · rintro ⟨wx,h⟩
      rw [←H.section_range ev par] at wx
      obtain ⟨x,rfl⟩:=wx
      exact ⟨x,h,rfl⟩
  rw [←Finset.card_map f,e,outside_count]

private theorem frame_count :
    ((Finset.univ:Finset (Word 4)).filter (fun w=>ell4 w=0∧4≤wt (H.evalSection w))).card=
      (H.Fm.filter (fun w=>4≤wt w)).card:=by
  let J:=H.evalSection
  let B:Finset (Word 4):=Finset.univ.filter (fun w=>ell4 w=0 ∧ 4≤wt (J w))
  let f:Word 4↪Word 6:=⟨J,H.section_injective⟩
  have e:B.map f=H.Fm.filter (fun w=>4≤wt w):=by
    ext y
    simp only [B,Fm,Finset.mem_map,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨w,⟨q,l⟩,rfl⟩
      have wn:w≠0:=by
        intro z
        rw [z,J.map_zero,show wt (0:Word 6)=0 by decide] at l
        omega
      exact ⟨⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,wn,q⟩,rfl⟩,l⟩
    · rintro ⟨⟨w,mem,rfl⟩,l⟩
      exact ⟨w,⟨(Finset.mem_filter.mp mem).2.2,l⟩,rfl⟩
  rw [←Finset.card_map f,e]

theorem high_count (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (lo:5≤h) (up:h≤7) (m:D.nConst=2*h+1) (ns:D.markSum≠0) (s:D.qBase D.markSum=0)
    (Q:Word 6→F) (par:∀ x,2∣wt (T.eval x))
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x):
    (2*h+1:ℤ)+eps h=8+2*((H.Fm.filter (fun w=>4≤wt w)).card:ℤ) :=by
  let J:=H.evalSection
  have a:=H.shift_count ev par
  have bb:=H.frame_count
  have total:(∑ x:Word 6,D.signedMarks h x)=(2*h+1:ℤ)+eps h:=by
    simp only [signedMarks,Finset.sum_add_distrib,←Finset.mul_sum,D.mark_mass_total]
    have sum:(∑ x:Word 6,atom D.markSum x)=1:=atom_sum _
    rw [sum,mul_one,m,Nat.cast_add,Nat.cast_mul]
    rfl
  have z:=Equiv.sum_comp H.E.toEquiv (D.signedMarks h)
  rw [Fintype.sum_prod_type,total] at z
  change (∑ p:Word 2,∑ w:Word 4,D.signedMarks h (H.E (p,w)))=_ at z
  rw [Finset.sum_comm] at z
  have law' (p:Word 2) (w:Word 4):D.signedMarks h (H.E (p,w))=
      if hyper p+ell4 w=0∧4≤wt (J w+p 1 • referenceSix) then 1 else 0:=by
    rw [H.selected hk hd ev hf hi br hr empty h lo up m ns s Q par law,H.form,
      ←coordinate_permute_wt H.e,H.eval_chart]
  have b (w:Word 4):
      (∑ p:Word 2,D.signedMarks h (H.E (p,w)))=
      (if 4≤wt (J w+referenceSix) then (1:ℤ) else 0)+
         2*(if ell4 w=0∧4≤wt (J w) then 1 else 0):=by
    simp only [law']
    exact localCount (J w) (ell4 w)
  have b' := Finset.sum_congr (s₁:=(Finset.univ:Finset (Word 4))) rfl (fun w _=>b w)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at b'
  have a' : (∑ w:Word 4,if 4≤wt (J w+referenceSix) then (1:ℤ) else 0)=8:=by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast a
  have bb':(∑ w:Word 4,if ell4 w=0∧4≤wt (J w) then (1:ℤ) else 0)=
      ((H.Fm.filter (fun w=>4≤wt w)).card:ℤ):=by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast bb
  rw [a',bb'] at b'
  exact z.symm.trans b'

end Binary57.Chart.SixSingRankFive
