import Binary57.PentagonLoss
namespace Binary57.PentagonModel
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D v)

noncomputable def E (ξ:Word 2):ℤ:=∑ x:Word 6,extra M ξ x
noncomputable def H (ξ:Word 2):ℤ:=∑ x:Word 6,fourExtra M ξ x

theorem nonneg (ξ:Word 2) : 0≤E M ξ ∧ 0≤H M ξ :=
  ⟨Finset.sum_nonneg (fun x _=>by unfold extra; split <;> omega),
    Finset.sum_nonneg (fun x _=>by unfold fourExtra; split <;> omega)⟩

theorem syndrome_lower (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (ξ:Word 2) (ne:ξ≠0) (par:2∣(D.group (dotHom ξ)).card) (c:Word 5)
    (decmp:∀ x,L M ξ x=base c x+2*extra M ξ x+4*fourExtra M ξ x)
    (zero:¬mismatch c pin) (nonzero:∃ i:Fin 6,mismatch c (axes i)) :
    2≤E M ξ := by
  have pinMod:=cut_mod M hk ev ub ξ ne par c decmp pin
  have zeroMod:=not_ne_iff.mp zero
  have pinSum:(∑ x∈cut pin,extra M ξ x)=E M ξ:=by
    unfold E cut
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x mx
    by_cases t:v x=3
    · rw [cut_odd x t,if_pos rfl]
    · simp [extra,t]
  rw [pinSum] at pinMod
  unfold mismatch at zero
  have z:(E M ξ)%2=0:=by omega
  obtain ⟨i,mi⟩:=nonzero
  have mode:=cut_mod M hk ev ub ξ ne par c decmp (axes i)
  change (_/4)%4 ≠ _%4 at mi
  have neCut: (∑ x∈cut (axes i),extra M ξ x)≠0:=by
    intro t; rw [t,mul_zero,add_zero] at mode; exact mi mode
  have enonneg (x:Word 6):0≤extra M ξ x:=by unfold extra; split <;> omega
  have lo:0≤∑ x∈cut (axes i),extra M ξ x:=Finset.sum_nonneg (fun x _=>enonneg x)
  have hi:(∑ x∈cut (axes i),extra M ξ x)≤E M ξ:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>enonneg x)
  omega

theorem sum_decomp (ξ:Word 2) (c:Word 5)
    (decmp:∀ x,L M ξ x=base c x+2*extra M ξ x+4*fourExtra M ξ x) :
    (∑ x:Word 6,L M ξ x)=cost c+2*E M ξ+4*H M ξ := by
  simp only [decmp,Finset.sum_add_distrib,←Finset.mul_sum,cost,E,H]

theorem group20 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (ub:delta C≠128) (org:D.layerMass 0= -2)
    (ξ:Word 2) (ne:ξ≠0) (size:(D.group (dotHom ξ)).card=20) (c:Word 5)
    (orig:(D.halfMass (M.coord 0) ξ:F)=scalar c 0)
    (decmp:∀ x,L M ξ x=base c x+2*extra M ξ x+4*fourExtra M ξ x) :
    (∀ x:Word 6,scalar c x=0) ∧ 2≤E M ξ ∧
    2*E M ξ+4*H M ξ=12 := by
  have p:=M.parity_origin hk ev ub ξ ne
  rw [size,org] at p
  have j:D.halfMass (M.coord 0) ξ=4:=by omega
  rw [j] at orig
  have o:scalar c 0=0:=orig.symm.trans (by decide)
  have b:=total_loss M hk ev hi ub ξ ne
  rw [size,sum_decomp M ξ c decmp] at b
  norm_num at b
  have n:=nonneg M ξ
  have low:cost c≤12:=by omega
  obtain ⟨zero,wit⟩:=syndrome20 c o low
  have extra:=syndrome_lower M hk ev ub ξ ne (by rw [size]; decide) c decmp zero wit
  rcases rows20 c o low with ⟨cost0,scalar0⟩|cost12
  · exact ⟨scalar0,extra,by omega⟩
  · omega

theorem group16 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (ub:delta C≠128) (org:D.layerMass 0= -2)
    (ξ:Word 2) (ne:ξ≠0) (size:(D.group (dotHom ξ)).card=16) (c:Word 5)
    (orig:(D.halfMass (M.coord 0) ξ:F)=scalar c 0)
    (decmp:∀ x,L M ξ x=base c x+2*extra M ξ x+4*fourExtra M ξ x) :
    (cost c=11 ∨ cost c=15) ∧ 3≤(fourZero c).card ∧
    (cost c=11→2≤E M ξ) ∧ cost c+2*E M ξ+4*H M ξ=19 := by
  have p:=M.parity_origin hk ev ub ξ ne
  rw [size,org] at p
  have j:D.halfMass (M.coord 0) ξ=3:=by omega
  rw [j] at orig
  have o:scalar c 0=1:=orig.symm.trans (by decide)
  have b:=total_loss M hk ev hi ub ξ ne
  rw [size,sum_decomp M ξ c decmp] at b
  norm_num at b
  have n:=nonneg M ξ
  have low:cost c≤19:=by omega
  obtain ⟨zero,wit⟩:=syndrome16 c o low
  have extra (a:cost c=11 ∨ cost c=19):2≤E M ξ:=
    syndrome_lower M hk ev ub ξ ne (by rw [size]; decide) c decmp zero (wit a)
  rcases rows16 c o low with ⟨r,f⟩|cost19
  · exact ⟨r,f,(fun h=>extra (Or.inl h)),by omega⟩
  · have h:=extra (Or.inr cost19); omega
end Binary57.PentagonModel
