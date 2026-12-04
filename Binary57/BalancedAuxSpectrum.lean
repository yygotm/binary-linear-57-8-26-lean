import Binary57.NonzeroMarkProfile
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem sign_energy (hr:Module.finrank F (radical C)=2) (f:Word 6→F):
    (∑ u,(D.FT (fun x=>sign (f x)) u)^2)=4096:=by
  rw [D.plane_norm hr]; simp only [pow_two,sign_sq,Finset.sum_const,Finset.card_univ,show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul]; decide

 
theorem balanced_six (hr:Module.finrank F (radical C)=2) (g:Word 6→F) (dg:degreeLE 2 g) (mg:mass g=32):
    ∀ u,16∣D.FT (fun x=>sign (g x)) u:=by
  let W:=D.FT (fun x=>sign (g x)); let A:=CodeArithmetic.polarMap dg; let r:=Module.finrank F A.range
  have energy:(∑ u,(W u)^2)=4096:=D.sign_energy hr g
  have ub:r≤6:=by have e:=Submodule.finrank_le A.range; rwa [Module.finrank_fin_fun] at e
  have zero:W 0=0:=by
    have h:=signed_weight g
    have v:(∑ x,((g x).val:ℤ))=(mass g:ℤ):=by simp only [mass,Nat.cast_sum]
    rw [v,mg] at h; simpa [W,FT,pk,sign] using h
  have squares (u:Word 6):(W u)^2=0 ∨ (W u)^2=(2:ℤ)^(12-r):=by
    let l:=D.quotientPair u
    have pol:HasPolar (fun x=>g x+l x) A:=by
      intro x y; dsimp only; rw [map_add,map_zero,add_zero,hasPolar_of_degree dg x y]; dsimp [A]; ring
    have h:=gauss_squared pol
    change (∑ x,sign (g x+l x))^2=0 ∨ (∑ x,sign (g x+l x))^2=(2:ℤ)^(12-r) at h
    simpa only [W,FT,pk,l,sign_add] using h
  have less:r<6:=by
    by_contra! no; have full:r=6:=by omega
    have bound (u:Word 6):(W u)^2≤64-Binary57.atom (0:Word 6) u*64:=by
      by_cases z:u=0
      · subst u; rw [zero]; decide +revert
      · have sq:=squares u; rw [full] at sq; change (W u)^2=0 ∨ (W u)^2=64 at sq; rw [Binary57.atom,if_neg z,zero_mul,sub_zero]; omega
    have t:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>bound x)
    simp only [energy,Finset.sum_sub_distrib,←Finset.sum_mul,Binary57.atom,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      Finset.sum_const,Finset.card_univ,show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul] at t
    norm_num at t
  have check:∀ a:Fin 129,∀ j:Fin 6,((a.val:ℤ)-64)^2=(2:ℤ)^(12-j.val) → 16∣(a.val:ℤ)-64:=by decide +kernel
  intro u
  have b:(W u)^2≤4096:=energy ▸ Finset.single_le_sum (s:=Finset.univ) (fun y _=>sq_nonneg (W y)) (Finset.mem_univ u)
  have l: -64≤W u:=by by_contra! bad; nlinarith [mul_nonneg (show 0≤ -65-W u by omega) (show 0≤ -W u by omega)]
  have h:W u≤64:=by by_contra! bad; nlinarith [mul_nonneg (show 0≤W u-65 by omega) (show 0≤W u by omega)]
  let a:Fin 129:=⟨(W u+64).toNat,by omega⟩
  have rep:(a.val:ℤ)-64=W u:=by change ((W u+64).toNat:ℤ)-64=W u; omega
  rcases squares u with z|z
  · change 16∣W u; rw [show W u=0 by nlinarith [sq_nonneg (W u)]]; exact dvd_zero _
  · rw [←rep] at z; change 16∣W u; rw [←rep]; exact check a ⟨r,less⟩ z

theorem balanced_eval (hr:Module.finrank F (radical C)=2) (g:Word 6→F) (mg:mass g=32) (p:Word 6) (np:p≠0):
    4*D.multEval (fun x=>((g x).val:ℤ)) p=64+D.FT (fun x=>sign (g x)) p:=by
  have two:=D.mult_eval_bits (fun x=>((g x).val:ℤ)) p
  have s:(∑ x,((g x).val:ℤ))=32:=by have e:=(Nat.cast_sum (R:=ℤ) (s:=Finset.univ) (f:=fun x:Word 6=>(g x).val)); change (∑ x,(g x).val)=32 at mg; exact e ▸ congrArg (fun w:ℕ=>(w:ℤ)) mg
  have row (x:Word 6):2*(((g x).val:ℤ)*D.pk p x)=D.pk p x-sign (g x)*D.pk p x:=by
    have h:2*((g x).val:ℤ)=1-sign (g x):=(by decide : ∀ a:F,2*(a.val:ℤ)=1-sign a) _; linear_combination D.pk p x*h
  have all:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>row x)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,D.plane_orthogonal hr,if_neg np] at all
  change 2*D.FT (fun x=>((g x).val:ℤ)) p=0-D.FT (fun x=>sign (g x)) p at all
  rw [s] at two; omega
end Binary57.Chart
