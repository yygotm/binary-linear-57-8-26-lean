import Binary57.DoublePartition
import Binary57.DoubleSection
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open Binary60.Low (supp mem_supp bitCases)
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 450000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

theorem frame_quadratic {g : V → F} (deg : degreeLE 2 g) (outside : ∀ z∈edges D,g z=0) (i : Fin 5) :
    g (A.pt i).val=g 0 := by
  let b (j : Fin 5) := g (A.pt j).val
  have scalar := degree_sum_zero deg (by decide)
  rw [A.split_fibres,Finset.sum_eq_zero outside,add_zero] at scalar
  change g 0+∑ j,b j=0 at scalar
  have sm : ∑ z,g z • z=0 := by
    have row (x : V) : g x • x=if g x≠0 then x else 0 := by rcases bitCases (g x) with h|h <;> simp [h]
    simp only [row,←Finset.sum_filter]; exact support_sum deg (by decide)
  have van : ∑ z∈edges D,g z • z=0 := Finset.sum_eq_zero fun z hz => by rw [outside z hz,zero_smul]
  rw [A.split_fibres,van,smul_zero,zero_add,add_zero] at sm
  have eq := congrArg A.eval sm
  simp only [map_sum,map_smul,A.at_point,map_zero] at eq
  change (∑ j,b j • face j)=0 at eq
  have form := (by decide +kernel : ∀ b : Word 5,(∑ j,b j • face j)=0 → ∀ i,b i=∑ j,b j) b eq i
  change b i=g 0; rw [form]; exact (by decide : ∀ a b : F,a+b=0 → b=a) _ _ scalar

include A in
theorem frame_affine {g : V → F} (deg : degreeLE 1 g) (outside : ∀ z∈edges D,g z=0) :
    ∀ z,g z=0 := by
  by_contra! ex
  have lo := minimum_mass 1 g deg ex
  have lim : mass g≤6 := by
    unfold mass; rw [A.split_fibres]
    have van : (∑ z∈edges D,(g z).val)=0 := Finset.sum_eq_zero (fun z hz => by rw [outside z hz]; decide)
    rw [van,add_zero]
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show (g (A.pt i).val).val≤1 by have := (g (A.pt i).val).val_lt; omega)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at b
    have := (g 0).val_lt; change (g 0).val<2 at this; omega
  change 16≤2^1*mass g at lo; omega

theorem empty_twist (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val)
    (ell : delta C=96) (top : ∀ x:C,wt x.val≤48)
    (van : ∀ z∈edges D,∀ u,heightParity (D.word z u).val=0) :
    ∃ t : V,∀ i u,heightParity (D.word (A.pt i).val (u+t)).val-heightParity (D.word (A.pt i).val u).val=1 := by
  let f := fun x : C => heightParity x.val
  have zero : D.fibreH 0 0= -7 := by change height (D.coords 0).val= -7; rw [map_zero]; norm_num [height,halfBit]
  have eq (z u t : V) : D.word z (u+t)=D.word z u+D.rootL t := by
    change D.coords (z,u+t)=D.coords (z,u)+D.coords (0,t); rw [←map_add]; simp
  have deg {r : Nat} {p : C → F} (d : degreeLE r p) (u : V) : degreeLE r (fun z => p (D.word z u)) := by
    have h := A.restrict_degree d (fun _ => 0) u
    simpa [liftAt,shiftMap] using h
  have found : ∃ t : V,f (D.word 0 t)-f (D.word 0 0)=1 := by
    by_contra! no
    have bits (t : V) : ((D.fibreH 0 t:ℤ):F)=1 := by
      have h := (bitCases _).resolve_right (no t)
      change ((D.fibreH 0 t:ℤ):F)-((D.fibreH 0 0:ℤ):F)=0 at h
      rw [zero,show ((-7:ℤ):F)=1 by decide] at h; exact sub_eq_zero.mp h
    have row (t : V) : (if t=0 then (-7:ℤ) else 1)≤D.fibreH 0 t := by
      split_ifs with e
      · rw [e,zero]
      · have nn := (D.height_bounds_frame hk hd ev ell top (z:=0) (u:=t) (fun h => e (congrArg Prod.snd h))).1
        have h := bits t; by_contra! neg; have eq : D.fibreH 0 t=0 := by omega
        rw [eq,Int.cast_zero] at h; exact zero_ne_one h
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => row u)
    rw [D.height_sum_frame hk ev ell,D.q_zero,show D.constCount 0=0 by simp [Chart.constCount]] at total
    have sum : (∑ t : V,if t=0 then (-7:ℤ) else 1)=8 := by decide +kernel
    rw [sum,show (0:F).val=0 by decide] at total; omega
  obtain ⟨t,ht⟩ := found
  let g := diff (D.rootL t) f
  have gd : degreeLE 2 g := radical_difference_deg ev (D.root t)
  have val (z u : V) : g (D.word z u)=f (D.word z (u+t))-f (D.word z u) := by simp only [g,diff,eq]
  have vanish (z : V) (hz : z∈edges D) (u : V) : g (D.word z u)=0 := by rw [val]; dsimp only [f]; rw [van z hz,van z hz,sub_self]
  have point (i : Fin 5) : g (D.word (A.pt i).val 0)=1 := by
    rw [A.frame_quadratic (deg gd 0) (fun z hz => vanish z hz 0),val,zero_add]; exact ht
  refine ⟨t,fun i u => ?_⟩
  have once := deg (gd (D.rootL u)) 0
  have e := A.frame_affine once (fun z hz => by
    change g (D.word z 0+D.rootL u)-g (D.word z 0)=0
    rw [←eq,vanish z hz,vanish z hz,sub_self]) (A.pt i).val
  change g (D.word (A.pt i).val 0+D.rootL u)-g (D.word (A.pt i).val 0)=0 at e
  rw [←eq,zero_add,point] at e
  exact (val _ _).symm.trans (sub_eq_zero.mp e)

end Binary57.FiveFrame
