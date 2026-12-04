import Binary57.DoubleSpectrum
import Binary57.DoubleLayer
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

theorem root_coefficient (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96)
    (v : Fin 5 → V) (ξ : V) (nz : ξ≠0) :
    walsh (A.corrected v) ξ=2*(4-((D.group (dotHom ξ)).card:ℤ))*sign (dot ξ (∑ j,v j)) := by
  let ρ := ∑ j,v j
  have z : A.origin v 0=ρ := by simp [origin,ρ]
  have sg : D.signedGroup (dotHom ξ) 0=((D.group (dotHom ξ)).card:ℤ) := by simp [Chart.signedGroup,sign]
  have wm : walsh (A.liftedHeight v 0) ξ=
      (-2*((D.group (dotHom ξ)).card:ℤ))*sign (dot ξ ρ) := by
    change walsh (fun u => D.fibreH 0 (u+A.origin v 0)) ξ=_
    rw [walsh_move,D.walsh_height hk ev ell 0 ξ nz,sg,z]
  have atom8 : walsh (fun x => 8*atom ρ x) ξ=8*sign (dot ξ ρ) := by simp [walsh,atom,mul_ite,ite_mul]
  have sum : walsh (A.corrected v) ξ=walsh (A.liftedHeight v 0) ξ+walsh (fun x => 8*atom ρ x) ξ := by
    simp only [corrected,walsh,add_mul,Finset.sum_add_distrib,ρ]
  rw [sum,wm,atom8]; change _=2*(4-_)*sign (dot ξ ρ); ring

theorem root_spectrum (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96)
    (v : Fin 5 → V) (d : V) (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u)
    (ξ : V) (nz : ξ≠0) :
    (dot d ξ=0 → walsh (A.corrected v) ξ=2 ∨ walsh (A.corrected v) ξ= -6) ∧
    (dot d ξ≠0 → walsh (A.corrected v) ξ=0 ∨ walsh (A.corrected v) ξ=8 ∨ walsh (A.corrected v) ξ= -8) := by
  have wb := A.root_coefficient hk ev ell v ξ nz
  have c := A.type_congruences v d rep hk ev ell ξ nz
  have cap := D.frequency_cap hk hd ev ell ξ nz
  let ρ := ∑ j,v j
  change _=2*(4-_)*sign (dot ξ ρ) at wb
  rw [dot_comm ξ] at wb
  constructor <;> intro h
  · have res := c.1 h
    change _%4=if dot ρ ξ=0 then 3 else 1 at res
    by_cases b : dot ρ ξ=0 <;> simp [sign,b] at wb res <;> omega
  · have res := c.2 h
    by_cases b : dot ρ ξ=0 <;> simp [sign,b] at wb <;> omega

theorem root_height (v : Fin 5 → V) : A.corrected v (∑ j,v j)=1 := by
  let ρ := ∑ j,v j
  have z : ρ+A.origin v 0=0 := by rw [origin,map_zero,zero_add]; exact (add_eq_zero_iff_eq _ _).mpr rfl
  change D.fibreH 0 (ρ+A.origin v 0)+8*atom ρ ρ=1
  rw [z]; change height (D.coords (0,0)).val+_=1
  rw [show D.coords (0,0)=0 from D.coords.map_zero]
  norm_num [height,halfBit,atom]

theorem corrected_parity (v : Fin 5 → V) (u : V) :
    (A.corrected v u:F)=heightParity (A.liftAt v 0 u).val := by
  rw [corrected,Int.cast_add,Int.cast_mul,show ((8:ℤ):F)=0 by decide,zero_mul,add_zero,A.lift_value]; rfl

theorem corrected_mass (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (ell : delta C=96) (m : (D.group 0).card=0) (v : Fin 5 → V) : ∑ u,A.corrected v u=10 := by
  simp only [corrected,Finset.sum_add_distrib,←Finset.mul_sum]
  have ws : (∑ x,A.liftedHeight v 0 x)=∑ x,D.fibreH 0 x := Equiv.sum_comp (Equiv.addRight (A.origin v 0)) (D.fibreH 0)
  rw [ws,D.full_height_sums hk ev ell m,D.q_zero]; simp [atom]

theorem corrected_nn (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val)
    (ell : delta C=96) (v : Fin 5 → V) (u : V) : 0≤A.corrected v u := by
  by_cases e : u=∑ j,v j
  · subst u; rw [A.root_height]; decide
  let t := u+A.origin v 0
  have ne : t≠0 := by
    change u+(A.shiftMap v 0+∑ j,v j)≠0
    rw [map_zero,zero_add]; exact fun h => e ((add_eq_zero_iff_eq _ _).mp h)
  have nz : D.word 0 t≠0 := fun h => ne (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp h))
  have w := D.singular_low hk hd ev ell D.q_zero (fun h : ((0:V),t)=(0:V×V) => ne (congrArg Prod.snd h))
  have h := D.fibre_height hk ev ell 0 t; rw [D.q_zero,show (0:F).val=0 by decide] at h
  simp only [corrected,atom,if_neg e,mul_zero,add_zero]
  change 0≤D.fibreH 0 t
  omega
end Binary57.FiveFrame
