import Binary57.MultiplicityPeriods
import Binary57.BalancedAuxSpectrum
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

noncomputable def biasBit (b:Word 6→ℤ) (u:Word 6):F:=D.qBase u+((D.multEval b u/2:ℤ):F)

private theorem signed_price (n v:ℤ) (nn:n≠0) (bit:v=1 ∨ v= -1):256*(1-v)≤2*(16*n)^2:=by
  have sq:1≤n^2:=by
    rcases (show n≤ -1 ∨ 1≤n by omega) with l|l
    · nlinarith [mul_nonneg (show 0≤ -1-n by omega) (show 0≤ -n by omega)]
    · nlinarith [mul_nonneg (show 0≤n-1 by omega) (show 0≤n by omega)]
  rcases bit with rfl|rfl <;> nlinarith

 
theorem bias_large (hr:Module.finrank F (radical C)=2) (g:Word 6→F) (dg:degreeLE 2 g) (mg:mass g=32)
    (b:Word 6→ℤ) (zero:∀ u,D.FT (fun y=>sign (g y)) u=0 → D.biasBit b u=0) :
    32≤∑ u,sign (D.biasBit b u):=by
  let W:=D.FT (fun y=>sign (g y)); let H:=fun u=>sign (D.biasBit b u)
  have row (u:Word 6):256*(1-H u)≤2*(W u)^2:=by
    by_cases z:W u=0
    · change 256*(1-sign (D.biasBit b u))≤2*(W u)^2; rw [zero _ z,z]; decide
    · obtain ⟨n,hn⟩:=D.balanced_six hr g dg mg u; change W u=16*n at hn
      have nn:n≠0:=fun e=>z (hn.trans (by rw [e,mul_zero]))
      have bit:H u=1 ∨ H u= -1:=(by decide : ∀ v:F,sign v=1 ∨ sign v= -1) _
      rw [hn]; exact signed_price n (H u) nn bit
  have all:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Word 6))) (fun u _=>row u)
  have energy:(∑ u,(W u)^2)=4096:=D.sign_energy hr g
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib,energy] at all
  simp only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul,mul_one] at all
  change 32≤∑ u,H u; omega

 
theorem bias_period (ev:∀ x:C,2∣wt x.val) (b:Word 6→ℤ) (nn:∀ x,0≤b x) (u:Word 6) (zu:D.multEval b u=0):
    (D.FT (fun t=>sign (D.biasBit b t)) u)^2=(∑ t,sign (D.biasBit b t))^2:=by
  let H (t:Word 6):ℤ:=sign (D.biasBit b t)
  have row (t:Word 6):H (t+u)=D.pq u*(H t*D.pk u t):=by
    have q:D.qBase (t+u)=D.qBase t+D.qBase u+D.quotientPair u t:=by unfold qBase; rw [map_add,halfBit_add ev]; rfl
    change sign (D.qBase (t+u)+_)=sign (D.qBase u)*(sign (D.qBase t+_)*sign (D.quotientPair u t))
    rw [D.eval_period b nn u zu t,q]; simp only [sign_add]; ring
  have shifted:(∑ t,H (t+u))=∑ t,H t:=Equiv.sum_comp (Equiv.addRight u) H
  simp_rw [row] at shifted; rw [←Finset.mul_sum] at shifted
  change D.pq u*D.FT H u=∑ t,H t at shifted
  have sq:=congrArg (·^2) shifted; rw [mul_pow,show (D.pq u)^2=1 by exact (by decide : ∀ a:F,(sign a)^2=1) _,one_mul] at sq
  exact sq

theorem bias_small (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) (b:Word 6→ℤ)
    (nn:∀ x,0≤b x) (zero:b 0=0) (small:(∑ y,b y)=3 ∨ (∑ y,b y)=4) (even:∀ p,2∣D.multEval b p):
    (∑ t,sign (D.biasBit b t))<32:=by
  by_contra! high
  let G:=∑ t,sign (D.biasBit b t); let W:=D.FT (fun t=>sign (D.biasBit b t))
  have many:=D.many_zero_eval hr b nn zero small even
  have bound (u:Word 6):1024*D.zeroEval b u≤(W u)^2:=by
    unfold zeroEval; split_ifs with z
    · rw [mul_one,D.bias_period ev b nn u z]; change 1024≤G^2; change 32≤G at high
      nlinarith [mul_nonneg (sub_nonneg.mpr high) (show 0≤G by omega)]
    · simpa only [mul_zero] using sq_nonneg (W u)
  have all:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Word 6))) (fun u _=>bound u)
  have en:(∑ u,(W u)^2)=4096:=D.sign_energy hr (D.biasBit b)
  rw [←Finset.mul_sum,en] at all; omega
end Binary57.Chart
