import Binary57.DoubleParity
import Binary57.FrameMultiplicity
import Binary57.PeakFrequency
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 180000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

def origin (v : Fin 5 → V) (z : V) := A.shiftMap v z+∑ j,v j
def liftedHeight (v : Fin 5 → V) (z u : V) := D.fibreH z (u+A.origin v z)
def corrected (v : Fin 5 → V) (x : V) := A.liftedHeight v 0 x+8*atom (∑ j,v j) x

theorem lift_value (v : Fin 5 → V) (z u : V) : A.liftedHeight v z u=height (A.liftAt v z u).val := by
  change height (D.word z (u+A.origin v z)).val=height (D.word z (A.origin v z+u)).val
  rw [add_comm u]

theorem at_edge (v : Fin 5 → V) (a b : Fin 5) :
    A.origin v ((A.pt a).val+(A.pt b).val)=v a+v b+∑ j,v j := by
  have pt (j : Fin 5) : A.shiftMap v (A.pt j).val+∑ i,v i=v j := by
    have h := A.lift_point v j 0
    have p := congrArg Prod.snd (D.coords.injective h)
    simpa only [liftAt,Chart.word,add_zero] using p
  let ρ := ∑ j,v j
  have eq (j : Fin 5) : A.shiftMap v (A.pt j).val=v j+ρ := by
    have e := congrArg (fun x : V => x+ρ) (pt j)
    change (A.shiftMap v (A.pt j).val+ρ)+ρ=v j+ρ at e
    rwa [add_assoc,(add_eq_zero_iff_eq ρ ρ).mpr rfl,add_zero] at e
  rw [origin,map_add,eq,eq]; change (v a+ρ+(v b+ρ))+ρ=_
  have z := (add_eq_zero_iff_eq ρ ρ).mpr rfl
  calc
    _=(v a+v b)+(ρ+ρ)+ρ := by abel
    _=_ := by rw [z,add_zero]

theorem equal_sign_xor {I : Type*} [Fintype I] (a b : I → F) (eq : ∑ i,sign (a i)=∑ i,sign (b i)) :
    (4:ℤ)∣(∑ i,sign (a i+b i))-Fintype.card I := by
  have row (i : I) : (4:ℤ)∣sign (a i+b i)-1-(sign (a i)-sign (b i)) :=
    (by decide : ∀ u v : F,(4:ℤ)∣sign (u+v)-1-(sign u-sign v)) _ _
  have z := Finset.dvd_sum (s:=Finset.univ) (fun i _ => row i)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,eq,sub_self,sub_zero] using z

theorem edge_spectrum (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96) (m : (D.group 0).card=0)
    (v : Fin 5 → V) (d : V) (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u)
    (a b : Fin 5) (ab : a≠b) (ξ : V) (nz : ξ≠0) :
    let z := (A.pt a).val+(A.pt b).val
    let W := walsh (A.liftedHeight v z) ξ
    (dot d ξ=0 → W=2 ∨ W= -6 ∨ W=10) ∧ (dot d ξ≠0 → W=0 ∨ W=8 ∨ W= -8) := by
  let z := (A.pt a).val+(A.pt b).val
  let ρ := ∑ j,v j
  let T := A.liftedHeight v z
  let l := dotHom ξ
  let g := D.group l
  let B (j : Fin 5) (p : g) := (D.word (A.pt j).val (v j)).val p.val
  have live (j : Fin 5) : 2*(∑ p : g,sign (B j p))= -(1+sign (dot d ξ)) := by
    have eq := D.atom_sign hk ev ell (rep j) ξ nz
    have h : v j+(v j+d)=d := by rw [←add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,zero_add]
    rw [h] at eq
    change 2*(∑ p : g,sign ((D.word (A.pt j).val (v j)).val p.val))=_
    rw [Finset.sum_coe_sort g (fun p => sign ((D.word (A.pt j).val (v j)).val p))]
    exact eq
  have same := equal_sign_xor (B a) (B b) (by have := live a; have := live b; omega)
  have zq : D.q z=1 := by
    have qa := (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt a).property).2).2
    have qb := (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt b).property).2).2
    rw [show z=_ from rfl,D.q_add ev,qa,qb,A.B]; simp [face,ab]
  have zn : z≠0 := fun h => zero_ne_one ((h ▸ D.q_zero).symm.trans zq)
  have total : ∑ x,T x=10 := by
    calc _=∑ x,D.fibreH z x := Equiv.sum_comp (Equiv.addRight (A.origin v z)) (D.fibreH z)
         _=_ := by rw [D.full_height_sums hk ev ell m,zq]; decide
  have nn (x) : 0≤T x := by
    let u := x+A.origin v z
    have non : D.word z u≠0 := fun h => zn (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h))
    have w := hd _ (D.word z u).property (fun h => non (Subtype.ext h))
    have e := D.fibre_height hk ev ell z u; rw [zq,show (1:F).val=1 by decide] at e
    change 26≤wt (D.word z u).val at w; change 0≤D.fibreH z u; omega
  have cap := walsh_bounds T nn ξ; rw [total] at cap
  let s := D.liftSign l z (v a+v b)
  have add : D.word (A.pt a).val (v a)+D.word (A.pt b).val (v b)=D.word z (v a+v b) :=
    (D.coords.map_add _ _).symm
  have sx : (∑ p : g,sign (B a p+B b p))=s := by
    rw [Finset.sum_coe_sort g (fun p => sign ((D.word (A.pt a).val (v a)).val p+(D.word (A.pt b).val (v b)).val p))]; apply Finset.sum_congr rfl; intro p _
    exact congrArg sign (congrArg (fun x : C => x.val p) add)
  rw [sx,Fintype.card_coe] at same
  have wh := walsh_move (D.fibreH z) (A.origin v z) ξ
  change walsh T ξ=_ at wh
  rw [D.walsh_height hk ev ell z ξ nz,A.at_edge,dot_add_right,sign_add,dot_comm ξ (v a+v b)] at wh
  have sg := D.liftSign_eq l z (v a+v b)
  change s=D.signedGroup l z*sign (dot (v a+v b) ξ) at sg
  have rel : walsh T ξ= -2*s*sign (dot ρ ξ) := by rw [sg,dot_comm ρ,wh]; ring
  have c := A.type_congruences v d rep hk ev ell ξ nz
  change (dot d ξ=0 → g.card%4=if dot ρ ξ=0 then 3 else 1) ∧ (dot d ξ≠0 → 4∣g.card) at c
  change (4:ℤ)∣s-(g.card:ℤ) at same
  change (dot d ξ=0 → walsh T ξ=2 ∨ walsh T ξ= -6 ∨ walsh T ξ=10) ∧ (dot d ξ≠0 → walsh T ξ=0 ∨ walsh T ξ=8 ∨ walsh T ξ= -8)
  constructor <;> intro h
  · have residue := c.1 h
    by_cases e : dot ρ ξ=0 <;> simp [sign,e] at residue rel <;> omega
  · have residue := c.2 h
    by_cases e : dot ρ ξ=0 <;> simp [sign,e] at rel <;> omega

end Binary57.FiveFrame
