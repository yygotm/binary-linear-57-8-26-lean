import Binary57.JointScoreBound
import Binary57.SquareCorrelation
namespace Binary57.LocalPrices.JointCheck
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} (M:MassModel D v)

private theorem signal_square_identity (a v h:ℤ) (e:a=h ∨ a=v-h) :
    (4*a-2*v)^2=(4*h-2*v)^2 := by
  rcases e with e|e <;> rw [e] <;> ring

theorem joint_frequency (A:Model) (J:ChartMatches M A)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (br:delta C=112)
    (S:(Word 5×F)≃ₗ[F] Word 6) (e:F)
    (T:∀ g:Group, Fit M S e (threeDirections g)) (p:Freq) :
    let j (g:Group) (i:Point):ℕ:=((T g).half (point i)).toNat
    let a:ℤ:=p.origin A+∑ i:Point,p.eval A i ((A.scalar p.group i).signal (j p.group i))
    0≤a ∧ a≤p.cap A := by
  dsimp only
  let g:=p.group
  let ξ:=threeDirections g
  let n:ℤ:=A.size g
  let d:Word 6→+F:=dotHom (pt p.phase.val)
  let q:Word 6→+F:=d.comp M.coord.symm.toLinearMap.toAddMonoidHom
  have dir:ξ≠0:=(by decide : ∀ g:Group,threeDirections g≠0) g
  have sz:(D.group (dotHom ξ)).card=A.size g:=(J.size g).symm
  have even:2∣(D.group (dotHom ξ)).card:=sz.symm ▸ J.sqGroup g
  have neven:(2:ℤ)∣n:=by
    change (2:ℤ)∣(A.size g:ℤ)
    exact_mod_cast J.sqGroup g
  have chg (i:Point):ch p.phase i=sign (d (point i)):=by
    rw [show ch p.phase i=charSign p.phase.val i from rfl,char_sign,dot_comm]
    rfl
  have real (i:Point):
      (A.scalar g i).signal (((T g).half (point i)).toNat)=4*(T g).half (point i)-2*v (point i) := by
    unfold ScalarRow.signal
    rw [Int.toNat_of_nonneg ((T g).nonnegative _ (point_ne i)).1,J.height]
  cases hs:p.squared
  · unfold Freq.origin Freq.eval Freq.cap
    simp only [hs,Bool.false_eq_true,ite_false,real,chg]
    have h:0≤(D.group (dotHom ξ)).card+
        ∑ x∈Finset.univ.erase 0,sign (d x)*(4*(T g).half x-2*v x) ∧
        (D.group (dotHom ξ)).card+
        ∑ x∈Finset.univ.erase 0,sign (d x)*(4*(T g).half x-2*v x)≤64:=(T g).walsh d
    rw [sz,←sum_nonzero] at h
    change 0≤n+(∑ i:Point,sign (d (point i))*((A.scalar g i).signal (((T g).half (point i)).toNat))) ∧
      n+(∑ i:Point,sign (d (point i))*((A.scalar g i).signal (((T g).half (point i)).toNat)))≤64
    simpa only [real] using h
  have square (i:Point):
      ((A.scalar g i).signal (((T g).half (point i)).toNat))^2=
        (D.signedGroup (dotHom ξ) (M.coord (point i)))^2 := by
    rw [real i]
    have eq:=D.scalar_signal hk ev (by omega : delta C≠128) (M.coord (point i)) ξ dir
    rw [M.off _ (point_ne i)] at eq
    exact (signal_square_identity _ _ _ ((T g).orient (point i))).trans ((congrArg (fun i:ℤ=>i^2) eq).symm)
  let f' (y:Word 6):ℤ:=sign (q y)*(((D.signedGroup (dotHom ξ) y)^2-n)/2)
  have f0:f' 0=(n*n-n)/2:=by
    unfold f'
    rw [map_zero,show sign (0:F)=1 by decide,one_mul,
      show D.signedGroup (dotHom ξ) 0=n by simp [signedGroup,sign,sz,n]]
    ring_nf
  have row (i:Point): p.eval A i ((A.scalar g i).signal (((T g).half (point i)).toNat))=
      f' (M.coord (point i)) := by
    unfold Freq.eval f'
    rw [hs,if_pos rfl,chg,←pow_two,square]
    have eq:q (M.coord (point i))=d (point i):=by
      change d (M.coord.symm (M.coord (point i)))=_
      rw [M.coord.symm_apply_apply]
    rw [eq]
  have total:p.origin A+(∑ i:Point,p.eval A i
      ((A.scalar g i).signal (((T g).half (point i)).toNat)))=∑ y:Word 6,f' y := by
    rw [Finset.sum_congr rfl (fun i _=>row i),sum_nonzero (fun x=>f' (M.coord x)),M.sum_off]
    have s:=Finset.sum_erase_add (s:=Finset.univ) f' (Finset.mem_univ 0)
    rw [f0,add_comm] at s
    unfold Freq.origin
    rw [hs,if_pos rfl]
    exact s
  have double:2*(∑ y:Word 6,f' y)=
      (∑ y:Word 6,sign (q y)*(D.signedGroup (dotHom ξ) y)^2)-n*∑ y:Word 6,sign (q y) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    have d2:D.signedGroup (dotHom ξ) y ^ 2 % 2=0:=by
      obtain ⟨t,ht⟩:=D.signedGroup_even _ even y
      rw [ht,pow_two,show (2*t)*(2*t)=2*(t*(2*t)) by ring]
      omega
    have de:2*((D.signedGroup (dotHom ξ) y^2-n)/2)=D.signedGroup (dotHom ξ) y^2-n:=by
      obtain ⟨k,hk⟩:=neven
      omega
    unfold f'
    calc
      _=sign (q y)*(2*(((D.signedGroup (dotHom ξ) y)^2-n)/2)) := by ring
      _=_ := by rw [de]; ring
  have chzero (h:p.phase=0):q=0:=by
    apply AddMonoidHom.ext; intro y
    change dot (M.coord.symm y) (pt p.phase.val)=0
    rw [h,show pt (0:Fin 64).val=(0:Word 6) by decide]
    simp [dot]
  have chnz (h:p.phase≠0):q≠0:=by
    intro z
    have eq (x:Word 6):d x=0:=by
      have e:=congrArg (fun t:Word 6→+F=>t (M.coord x)) z
      change d (M.coord.symm (M.coord x))=0 at e
      rwa [M.coord.symm_apply_apply] at e
    have zz:pt p.phase.val=0:=by
      apply (dotHom_eq_zero _).mp
      apply AddMonoidHom.ext; intro x
      exact eq x
    have hs:=index_pt p.phase
    rw [zz,index0] at hs
    exact h (Fin.ext hs.symm)
  have raw:=D.square_correlation hi (dotHom ξ) q
  dsimp only at raw
  rw [sz] at raw
  have charSum: (∑ y:Word 6,sign (q y))=if q=0 then 64 else 0:=by
    have z:=char_pair q (0:Word 6→+F)
    simpa only [AddMonoidHom.zero_apply,show sign (0:F)=1 by decide,mul_one,
      show (Fintype.card (Word 6):ℤ)=64 by decide] using z
  rw [charSum] at double
  rw [total]
  simp only [Freq.cap,hs,ite_true]
  by_cases hp:p.phase=0
  · rw [if_pos hp]
    rw [if_pos (chzero hp)] at raw double
    omega
  · rw [if_neg hp]
    rw [if_neg (chnz hp)] at raw double
    change 0≤(∑ y:Word 6,f' y) ∧ (∑ y:Word 6,f' y)≤64*(n/2)
    change 0≤_ ∧ _≤64*n at raw
    obtain ⟨k,tk⟩:=neven
    omega

end Binary57.LocalPrices.JointCheck
