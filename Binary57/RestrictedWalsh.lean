import Binary57.AuxiliaryDual
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

noncomputable def cutOn (f:Word 6→ℤ) (s:Word 6) (b:F) (y:Word 6):ℤ:=
  if D.quotientPair s y=b then f y else 0

theorem cut_transform (f:Word 6→ℤ) (s:Word 6) (b:F) (t:Word 6):
    2*D.FT (D.cutOn f s b) t=D.FT f t+sign b*D.FT f (t+s) := by
  have e (y:Word 6):
      2*(D.cutOn f s b y*D.pk t y)=f y*D.pk t y+sign b*(f y*D.pk (t+s) y) :=by
    have th:2*(if D.quotientPair s y=b then (1:ℤ) else 0)=1+sign b*D.pk s y:=
      (by decide : ∀ a b:F,2*(if a=b then (1:ℤ) else 0)=1+sign b*sign a) _ _
    have val:D.cutOn f s b y=(if D.quotientPair s y=b then (1:ℤ) else 0)*f y:=by
      unfold cutOn; split_ifs <;> simp
    rw [val,D.pk_add]
    linear_combination f y*D.pk t y*th
  simp only [FT,Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun y _=>e y),Finset.sum_add_distrib]

theorem wrong_membership_mass (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (h:ℕ) (m:D.nConst=2*h+1)
    (nz:D.markSum≠0) (qs:D.qBase D.markSum=0) (b:F)
    (bad:(b=0 ∧ h%2=1 ∧ D.planeMarkMass D.markSum=1) ∨
      (b=1 ∧ h%2=0 ∧ D.planeMarkMass D.markSum=0)):
    ∑ y,D.cutOn D.auxD D.markSum b y=if b=0 then 4+rho h else 8 := by
  have T:=D.cut_transform D.auxD D.markSum b 0
  have at0 (g:Word 6→ℤ):D.FT g 0=∑ y,g y:=by
    simp only [FT,pk,map_zero,LinearMap.zero_apply,show sign (0:F)=1 by decide,mul_one]
  rw [at0,at0,zero_add,D.aux_mass19 hk ev br hr hf h m nz] at T
  have v:=D.aux_ft hk ev br hr h m D.markSum
  rw [if_neg nz,add_zero,show D.pq D.markSum=1 by rw [pq,qs];decide] at v
  have h1:atom D.markSum D.markSum=1:=if_pos rfl
  rw [signedMarks,h1,mul_one] at v
  rcases bad with ⟨r,par,p⟩|⟨r,par,p⟩
  · rw [r,show sign (0:F)=1 by decide,one_mul,v,p,eps,if_neg (by omega)] at T
    rw [r,if_pos rfl]; omega
  · rw [r,show sign (1:F)= -1 by decide,neg_one_mul,v,p,eps,if_pos par] at T
    rw [r,if_neg one_ne_zero]; omega

theorem wrong_membership_cut (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (h:ℕ) (m:D.nConst=2*h+1)
    (nz:D.markSum≠0) (qs:D.qBase D.markSum=0) (b:F)
    (bad:(b=0 ∧ h%2=1 ∧ D.planeMarkMass D.markSum=1) ∨
      (b=1 ∧ h%2=0 ∧ D.planeMarkMass D.markSum=0))
    (t:Word 6) (bt:D.quotientPair D.markSum t=1) (qt:D.qBase t=0):
    D.multEval (D.cutOn D.auxD D.markSum b) t % 4 = 2 := by
  let s:=D.markSum
  have alt:D.quotientPair s s=0:=Symplectic.alternating ev (D.word s 0)
  have nt:t≠0:=by intro z; rw [z,map_zero] at bt; exact zero_ne_one bt
  have ts:t+s≠0:=by
    intro z
    have r: t=s:=(add_eq_zero_iff_eq _ _).mp z
    rw [r,alt] at bt
    exact zero_ne_one bt
  have no:t≠s:=fun r=>by rw [r,alt] at bt; exact zero_ne_one bt
  have no':t+s≠s:=fun r=>nt (add_right_cancel (r.trans (zero_add _).symm))
  have k:D.qBase (t+s)=1:=by rw [D.base_add ev,qs,qt,bt,zero_add,zero_add]
  have M:=D.wrong_membership_mass hk ev hf br hr h m nz qs b bad
  have V:=D.mult_eval_bits (D.cutOn D.auxD s b) t
  have T:=D.cut_transform D.auxD s b t
  have A:=D.aux_ft hk ev br hr h m t
  have B:=D.aux_ft hk ev br hr h m (t+s)
  simp only [pq,qt,k,show sign (0:F)=1 by decide,show sign (1:F)= -1 by decide,
    if_neg nt,if_neg ts,mul_one,add_zero] at A B
  rw [signedMarks,atom,if_neg no,mul_zero,add_zero] at A
  rw [signedMarks,atom,if_neg no',mul_zero,add_zero] at B
  change (∑ y,D.cutOn D.auxD s b y)=_ at M
  rw [M] at V
  rw [A,B] at T
  dsimp only [s] at V T
  rcases bad with ⟨r,_,_⟩|⟨r,_,_⟩ <;> rw [r] at V T ⊢
  · simp only [ite_true,show sign (0:F)=1 by decide,one_mul] at V T
    omega
  · simp only [if_neg one_ne_zero,show sign (1:F)= -1 by decide,neg_one_mul] at V T
    omega
end Binary57.Chart
