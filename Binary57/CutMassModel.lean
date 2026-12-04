import Binary57.CutCoordinates
import Binary57.MassModel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def cutPair (x y:Word 6):F:=q4Model (x+y)+q4Model x+q4Model y
noncomputable def cutMarks (h:ℕ) (y:Word 6):ℤ :=
  (if q4Model y=0 ∧ cutPair (cutU h) y=1 then 1 else 0)-eps h*Binary57.atom (cutS h) y

noncomputable def cutMass (h:ℕ) (x:Word 6):ℤ :=
  if x=0 then 0 else (∑ y:Word 6,cutMarks h y*(cutPair y x).val) - h+2*(q4Model x).val

theorem cutPair_transport (ev:∀ x:C,2∣wt x.val) (e:Word 6≃ₗ[F] Word 6)
    (q:∀ x,D.qBase (e x)=q4Model x) (x y:Word 6) :
    D.quotientPair (e x) (e y)=cutPair x y := by
  have z:=q (y+x)
  rw [map_add,D.base_add ev,q,q,add_comm y x] at z
  exact (by decide : ∀ a b c d:F,a+b+c=d→c=d+b+a)
    (q4Model y) (q4Model x) (D.quotientPair (e x) (e y)) (q4Model (x+y)) z

theorem mark_eval (hr:Module.finrank F (radical C)=2) (y:Word 6) :
    D.multEval D.planeMarkMass y=(D.aConst y:ℤ) := by
  unfold multEval planeMarkMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [atom_obs,aConst,Nat.cast_sum]
  apply Finset.sum_congr rfl; intro i mi
  have mark:i∈selected C:=marked_group D hr ▸ mi
  rw [D.phase_frequency i (Finset.mem_filter.mp mark).2]
  exact Marks.atom_obs (D.frequency i) (fun x=>((D.quotientPair x y).val:ℤ))


theorem cut_mass_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (hf:full C) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (low:4≤h) (high:h≤7) (m:D.nConst=2*h+1) (hs:D.markSum≠0) (mg:mass (D.auxG h)=36) :
    5≤h ∧ ∃ M:MassModel D (cutMass h),D.layerMass (M.coord (cutU h))=8 ∧
        (h≤6 → ∃ v,D.ht (M.coord (cutU h)) v=0) ∧
        (∀ x,D.qBase (M.coord x)=q4Model x) := by
  obtain ⟨lo,u,nu,cut⟩:=D.thirtysix_cut hk hd ev br hr hf h low high m hs mg
  have qu:=D.cut_direction_value hk ev br hr h lo high m u nu cut
  obtain ⟨qs,p⟩:=D.cut_at_sum hk ev br hr hi empty h lo high u cut
  obtain ⟨e,eu,es,law⟩:=D.cut_coordinates hk ev br hr h lo high u nu hs qu qs p
  have B := D.cutPair_transport ev e law
  have row (z:Word 6):D.planeMarkMass (e z)=cutMarks h z:=by
    have a:=cut (e z)
    simp only [signedMarks,outside,Finset.mem_filter,Finset.mem_univ,true_and,law,←eu,B] at a
    have same : Binary57.atom D.markSum (e z)=Binary57.atom (cutS h) z := by
      rw [←es,Binary57.atom,Binary57.atom]
      simp only [e.injective.eq_iff]
    rw [same] at a; unfold cutMarks; omega
  have shift (x:Word 6) : (D.aConst (e x):ℤ)=∑ z:Word 6,cutMarks h z*(cutPair z x).val := by
    have h0:=D.mark_eval hr (e x)
    rw [multEval,←Equiv.sum_comp e.toEquiv] at h0
    change (∑ z:Word 6,D.planeMarkMass (e z)*(D.quotientPair (e z) (e x)).val)=_ at h0
    simp only [row,B] at h0
    exact h0.symm
  have form (x:Word 6) (nx:x≠0) : D.layerMass (e x)=cutMass h x := by
    have h0:=D.heights_plane hk ev (by omega) (e x)
    rw [law,m,shift] at h0
    unfold cutMass
    rw [if_neg nx]
    change 2*D.layerMass (e x)=_ at h0
    push_cast at h0
    omega
  refine ⟨lo,⟨e,form⟩,?_,?_,law⟩
  · rw [form _ (by interval_cases h <;> decide)]
    interval_cases h <;> decide +kernel
  · intro small
    rw [eu]
    apply D.high_nonsingular_zero hk hd ev hi hr br empty u
    · rw [qu]; simp [show h≠7 by omega]
    · have ht:=form (cutU h) (by interval_cases h <;> decide)
      have high8:cutMass h (cutU h)=8:=by interval_cases h <;> decide +kernel
      have p:=D.heights_plane hk ev (by omega) u
      rw [←eu,law,m] at p
      change 2*D.layerMass (e (cutU h))=_ at p
      rw [ht,high8,eu] at p
      have w:q4Model (cutU h)=1:=by interval_cases h <;> decide
      rw [w,show (1:F).val=1 by decide] at p
      norm_num at p
      omega
end Binary57.Chart
