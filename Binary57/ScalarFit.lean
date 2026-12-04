import Binary57.ScalarSplit
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

structure Fit {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} (M:MassModel D v)
    (S:(Word 5×F)≃ₗ[F] Word 6) (e:F) (ξ:Word 2) where
  coeff : Word 16
  half : Word 6→ℤ
  half_zero : half 0=D.halfMass (M.coord 0) ξ
  orient : ∀ x,half x=D.halfMass (M.coord x) ξ ∨ half x=v x-D.halfMass (M.coord x) ξ
  nonnegative : ∀ x,x≠0→0≤half x ∧ half x≤v x
  loss_eq : ∀ x,x≠0→half x*(v x-half x)=D.loss (M.coord x) ξ
  even_coeff : ∀ x:Word 5,(half (S (x,e)):F)=poly coeff x
  odd_coeff : ∀ x:Word 5,(half (S (x,e+1)):F)=high coeff x+
    (if e=1 then (D.halfMass (M.coord 0) ξ:F) else 0)
  walsh : ∀ p:Word 6→+F,
    let sum:ℤ := (D.group (dotHom ξ)).card+
      ∑ x∈Finset.univ.erase 0,sign (p x)*(4*half x-2*v x)
    0≤sum ∧ sum≤64

  restricted : ∀ (H:Word 5→ₗ[F] Word 6),Function.Injective H→∀ q:Word 5→+F,
    let total:ℤ:=(D.group (dotHom ξ)).card+
      ∑ x∈Finset.univ.erase 0,sign (q x)*(4*half (H x)-2*v (H x))
    0≤total ∧ total≤64

variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} (M:MassModel D v)

 

theorem fit (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (ub:delta C≠128)
    (S:(Word 5×F)≃ₗ[F] Word 6) (e:F) (ξ:Word 2) (ne:ξ≠0)
    (even:∀ x:Word 5,S (x,e)≠0→(v (S (x,e)):F)=0)
    (odd:∀ x:Word 5,S (x,e+1)≠0→(v (S (x,e+1)):F)=1) :
    Nonempty (Fit M S e ξ) := by
  let f (x:Word 5×F):F := D.halfMass (M.coord (S x)) ξ
  have dg:degreeLE 2 f:=
    degree_precomp (G:=Word 5×F) (H:=Word 6) 2 S.toLinearMap.toAddMonoidHom
      (fun x:Word 6 => (D.halfMass (M.coord x) ξ:F)) (M.parity_degree ev ξ ne)
  obtain ⟨b,l,evenPoly,oddPoly⟩:=normalized_quadratic f dg e
  let p : Word 6→+F := l.toAddMonoidHom.comp S.symm.toLinearMap.toAddMonoidHom
  let j (x:Word 6):ℤ:=if p x=1 then v x-D.halfMass (M.coord x) ξ else D.halfMass (M.coord x) ξ
  have P (x:Word 5×F):p (S x)=l x:=by change l (S.symm (S x))=_; rw [S.symm_apply_apply]
  have orient (x:Word 6):j x=D.halfMass (M.coord x) ξ ∨ j x=v x-D.halfMass (M.coord x) ξ:=by
    unfold j; split <;> tauto
  have bounds (x:Word 6) (nx:x≠0):0≤j x ∧ j x≤v x:=by
    have side:=D.half_bounds hd ev (M.coord x) (M.coord.map_ne_zero_iff.mpr nx) ξ
    rw [M.off x nx] at side
    rcases orient x with t|t <;> rw [t] <;> omega
  have origin: f (0,0)=(D.halfMass (M.coord 0) ξ:F):=by
    change (D.halfMass (M.coord (S (0:(Word 5×F)))) ξ:F)=_
    rw [map_zero]
  have shift (x:Word 6) (nx:x≠0) :
      4*j x-2*v x=sign (p x)*D.signedGroup (dotHom ξ) (M.coord x) ∧
      j x*(v x-j x)=D.loss (M.coord x) ξ := by
    have eq:=D.scalar_signal hk ev ub (M.coord x) ξ ne
    rw [M.off x nx] at eq
    have sw:=Chart.signal_swaps (D.halfMass (M.coord x) ξ) (v x) (p x)
    change (4*j x-2*v x=_) ∧ (j x*(v x-j x)=_) at sw
    unfold loss; rw [M.off x nx]
    rw [eq]; exact sw
  refine ⟨⟨b,j,by simp [j],orient,bounds,fun x nx=>(shift x nx).2,?_,?_,?_,?_⟩⟩
  · intro x
    have rep:=evenPoly x
    change (D.halfMass (M.coord (S (x,e))) ξ:F)=_ at rep
    unfold j
    by_cases nz:S (x,e)=0
    · rw [nz,map_zero,if_neg zero_ne_one]; simpa only [nz] using rep
    · split
      · rw [Int.cast_sub,even x nz,zero_sub,(by decide : ∀ a:F,-a=a),rep]
      · exact rep
  · intro x
    have rep:=oddPoly x
    change (D.halfMass (M.coord (S (x,e+1))) ξ:F)+l (x,e+1)=_ at rep
    rw [origin] at rep
    unfold j
    by_cases nz:S (x,e+1)=0
    · have v:l (x,e+1)=0:=by rw [←P,nz,map_zero]
      rw [v,add_zero] at rep
      rw [nz,map_zero,if_neg zero_ne_one]; simpa only [nz] using rep
    · rw [P]
      by_cases g:l (x,e+1)=1
      · rw [if_pos g,Int.cast_sub,odd x nz]
        rw [g] at rep
        exact ((by decide : ∀ b:F,1-b=b+1) _).trans rep
      · have z := (Binary60.Low.bitCases (l (x,e+1))).resolve_right g
        rw [if_neg g]
        rwa [z,add_zero] at rep
  · intro q
    dsimp only
    let s (x:Word 6):ℤ:=D.signedGroup (dotHom ξ) (M.coord x)*sign ((p+q) x)
    let q' := (p+q).comp M.coord.symm.toLinearMap.toAddMonoidHom
    have law := D.full_signal hi (dotHom ξ) q'
    have eq:(∑ x:Word 6,s x)=∑ x:Word 6,D.signedGroup (dotHom ξ) x*sign (q' x):=by
      rw [←Equiv.sum_comp M.coord.toEquiv (fun y:Word 6=>D.signedGroup (dotHom ξ) y*sign (q' y))]
      apply Finset.sum_congr rfl
      intro x _
      change D.signedGroup (dotHom ξ) (M.coord x)*sign ((p+q) x)=
        D.signedGroup (dotHom ξ) (M.coord x)*sign ((p+q) (M.coord.symm (M.coord x)))
      rw [M.coord.symm_apply_apply]
    rw [←eq] at law
    have row (x:Word 6) (mx:x∈Finset.univ.erase 0):
        s x=sign (q x)*(4*j x-2*v x):=by
      rw [(shift x (Finset.mem_erase.mp mx).1).1]
      simp only [s,AddMonoidHom.add_apply,sign_add]
      ring
    have su:=Finset.sum_erase_add (s:=Finset.univ) s (Finset.mem_univ 0)
    rw [Finset.sum_congr rfl row,show s 0=((D.group (dotHom ξ)).card:ℤ) by
      simp [s,signedGroup,show sign (0:F)=1 by decide],add_comm] at su
    rwa [su]
  · intro H inj q
    dsimp only
    let H' := M.coord.toLinearMap.comp H
    let p' := p.comp H.toAddMonoidHom
    have J:Function.Injective H':=M.coord.injective.comp inj
    have bound:=D.restricted_shifted_signal hi H' J (dotHom ξ) p' q
    dsimp only at bound
    let s (x:Word 5):ℤ:=(sign (p (H x))*D.signedGroup (dotHom ξ) (M.coord (H x)))*sign (q x)
    change 0≤∑ x:Word 5,s x ∧ (∑ x:Word 5,s x)≤64 at bound
    have row (x:Word 5) (mx:x∈Finset.univ.erase 0):s x=sign (q x)*(4*j (H x)-2*v (H x)):=by
      have nz:H x≠0:=fun e=>(Finset.mem_erase.mp mx).1 (inj (e.trans (map_zero H).symm))
      rw [(shift (H x) nz).1]
      unfold s; ring
    have su:=Finset.sum_erase_add (s:=Finset.univ) s (Finset.mem_univ 0)
    rw [Finset.sum_congr rfl row,show s 0=((D.group (dotHom ξ)).card:ℤ) by
      simp [s,signedGroup,show sign (0:F)=1 by decide],add_comm] at su
    rwa [su]
end Binary57.LocalPrices
