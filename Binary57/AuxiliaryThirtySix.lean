import Binary57.NonzeroUnbalanced
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem spectrum_thirtysix (hr:Module.finrank F (radical C)=2) (g:Word 6→F) (dg:degreeLE 2 g) (mg:mass g=36)
    (u:Word 6):D.FT (fun x=>sign (g x)) u=8 ∨ D.FT (fun x=>sign (g x)) u= -8:=by
  let W:=D.FT (fun x=>sign (g x)); let A:=CodeArithmetic.polarMap dg
  have total:(∑ x,sign (g x))= -8:=by
    have h:=signed_weight g
    have v:(∑ x,((g x).val:ℤ))=(mass g:ℤ):=by simp only [mass,Nat.cast_sum]
    rw [v,mg] at h; exact h
  have base:=gauss_squared (hasPolar_of_degree dg)
  rw [total] at base
  have exp:(2:ℤ)^(2*6-Module.finrank F A.range)=64:=(base.resolve_left (by decide)).symm
  have row (p:Word 6):(W p)^2=0 ∨ (W p)^2=64:=by
    let l:=D.quotientPair p
    have pol:HasPolar (fun x=>g x+l x) A:=by
      intro x y; dsimp only; rw [map_add,map_zero,add_zero,hasPolar_of_degree dg x y]; dsimp [A]; ring
    have h:=gauss_squared pol
    change _=0 ∨ _=(2:ℤ)^(2*6-Module.finrank F A.range) at h; rw [exp] at h
    simpa only [W,FT,pk,l,sign_add] using h
  have nn (p:Word 6):0≤64-(W p)^2:=by rcases row p with eq|eq <;> omega
  have z:(∑ p,(64-(W p)^2))=0:=by
    rw [Finset.sum_sub_distrib,D.sign_energy hr g]; simp [show Fintype.card (Word 6)=64 by decide]
  have eq:=(Finset.sum_eq_zero_iff_of_nonneg (fun p _=>nn p)).mp z u (Finset.mem_univ _)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (show (W u)^2=(8:ℤ)^2 by omega)

theorem eval_thirtysix (hr:Module.finrank F (radical C)=2) (g:Word 6→F) (dg:degreeLE 2 g) (mg:mass g=36)
    (p:Word 6) (nz:p≠0):
    D.multEval (fun y=>((g y).val:ℤ)) p=16 ∨ D.multEval (fun y=>((g y).val:ℤ)) p=20:=by
  have two:=D.mult_eval_bits (fun x=>((g x).val:ℤ)) p
  have s:(∑ x,((g x).val:ℤ))=36:=by have e:=(Nat.cast_sum (R:=ℤ) (s:=Finset.univ) (f:=fun x:Word 6=>(g x).val)); change (∑ x,(g x).val)=36 at mg; exact e ▸ congrArg (fun w:ℕ=>(w:ℤ)) mg
  have row (x:Word 6):2*(((g x).val:ℤ)*D.pk p x)=D.pk p x-sign (g x)*D.pk p x:=by
    have h:2*((g x).val:ℤ)=1-sign (g x):=(by decide : ∀ a:F,2*(a.val:ℤ)=1-sign a) _; linear_combination D.pk p x*h
  have all:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>row x)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,D.plane_orthogonal hr,if_neg nz] at all
  change 2*D.FT (fun x=>((g x).val:ℤ)) p=0-D.FT (fun x=>sign (g x)) p at all
  rw [s] at two; rcases D.spectrum_thirtysix hr g dg mg p with eq|eq <;> omega

theorem thirtysix_excess (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (h:ℕ) (lh:4≤h) (uh:h≤7) (m:D.nConst=2*h+1)
    (hs:D.markSum≠0) (mg:mass (D.auxG h)=36) :
    h≠4 ∧ ∃ u:Word 6,u≠0 ∧ ∀ x,D.excess x=2*Binary57.atom u x:=by
  let b:=D.excess; let w:=D.multEval b; let g:=D.auxG h
  have nn (x:Word 6):0≤b x:=by change 0≤D.auxD x/2; have e:=D.aux_nonnegative hd ev x; omega
  have bz:b 0=0:=by simp [b,excess,auxD]
  have count:(∑ y,b y)=if h=4 then 1 else 2:=by
    have e:=(D.aux_cost20 hk ev br hr hf h m hs).1
    change 2*(∑ y,b y)=36+rho h+((D.auxG h 0).val:ℤ)-↑(mass (D.auxG h)) at e
    rw [mg] at e
    have at0:36+rho h+((D.auxG h 0).val:ℤ)=if h=4 then 38 else 40:=by
      rcases (show h=4 ∨ h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl|rfl <;> simp [auxG,rho,aConst,qBase,halfBit] <;> decide
    rw [at0] at e; split_ifs at e ⊢ <;> omega
  have even (p:Word 6):2∣w p:=by
    by_cases z:p=0
    · subst p; change 2∣D.multEval b 0; simp [multEval]
    · have t:=D.aux_eval19 hk ev br hr hf h m hs p z; rw [D.eval_decomposition hk ev br hr h m p] at t
      have a:=D.eval_thirtysix hr g (D.aux_quadratic ev h) mg p z
      change D.multEval (fun x=>((g x).val:ℤ)) p+2*w p=_ at t; omega
  have stats:=D.eval_moments hr b bz
  have no:h≠4:=by
    intro four; rw [if_pos four] at count
    have v (p:Word 6):w p=0:=by
      have a:=D.eval_bounds b nn p; change 0≤w p ∧ w p≤_ at a; have e:=even p; omega
    have f:=stats.1; change (∑ p,w p)=_ at f; simp only [v,Finset.sum_const_zero,count] at f; omega
  rw [if_neg no] at count
  have row (p:Word 6):(w p)^2=2*w p:=by
    have a:=D.eval_bounds b nn p; change 0≤w p ∧ w p≤_ at a; have e:=even p
    rcases (show w p=0 ∨ w p=2 by omega) with k|k <;> rw [k] <;> decide
  have sqs:(∑ x,(b x)^2)=4:=by
    have s:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _=>row p)
    rw [←Finset.mul_sum] at s; change (∑ p,w p)=_ ∧ (∑ p,(w p)^2)=_ at stats
    rw [stats.1,stats.2,count] at s; omega
  obtain ⟨u,hu⟩:∃ u,b u=2:=by
    by_contra! no
    have r (x:Word 6):(b x)^2=b x:=by
      have a:=Finset.single_le_sum (s:=Finset.univ) (fun y _=>nn y) (Finset.mem_univ x)
      rcases (show b x=0 ∨ b x=1 by have t:=no x; have l:=nn x; omega) with k|k <;> rw [k] <;> decide
    simp only [r,count] at sqs; omega
  have cut:=Finset.sum_erase_add (s:=Finset.univ) b (Finset.mem_univ u)
  have off:(∑ y∈(Finset.univ.erase u),b y)=0:=by omega
  refine ⟨no,u,fun z=>by rw [z,bz] at hu; omega,fun x=>?_⟩
  change b x=2*Binary57.atom u x
  by_cases z:x=u
  · subst x; simp [Binary57.atom,hu]
  · rw [Binary57.atom,if_neg z,mul_zero]; exact (Finset.sum_eq_zero_iff_of_nonneg (fun p _=>nn p)).mp off x (Finset.mem_erase.mpr ⟨z,Finset.mem_univ _⟩)
end Binary57.Chart
