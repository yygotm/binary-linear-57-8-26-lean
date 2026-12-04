import Binary57.CutAtMarkSum
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem cut_direction_value (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (h:ℕ) (lower:5≤h) (upper:h≤7)
    (m:D.nConst=2*h+1) (u:Word 6) (nu:u≠0)
    (cut:∀ p,D.signedMarks h p=if p∈D.outside u then 1 else 0) :
    D.qBase u=(if h=7 then 0 else 1) := by
  have mass:=D.signed_mass h m
  simp only [cut,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const, nsmul_eq_mul,mul_one] at mass
  have card:(D.outside u).card=if h=7 then 16 else 12:=by
    rcases (show h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl <;> norm_num [rho] at mass ⊢ <;> omega
  have gauss:=D.outside_fourier hk ev hr (Or.inr br) u 0
  have q0:D.qBase 0=0:=by simp [qBase,halfBit]
  by_cases seven:h=7
  · rw [if_pos seven]; apply (Binary60.Low.bitCases _).resolve_right; intro one
    have bad:=D.elliptic_twelve hk ev hr br u one; rw [if_pos seven] at card; omega
  · rw [if_neg seven]; apply (Binary60.Low.bitCases _).resolve_left; intro zero
    rw [if_neg seven] at card; simp [pk,pq,br,q0,zero,nu,sign,card] at gauss
end Binary57.Chart
