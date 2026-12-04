import Binary57.RootPlaneFourier
import Binary57.MarkedCounts
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C : BinaryCode 57} (D : Chart C 6 2)

theorem plane_sums (f : C → ℤ) (g : Word 6 → ℤ) (h : ∀ z u,f (D.word z u)=g z) :
    (∑ x:C,f x)=4*∑ z,g z := by
  rw [←Equiv.sum_comp D.coords.toEquiv f,Fintype.sum_prod_type]
  change (∑ z,∑ u,f (D.word z u))=_
  simp_rw [h]; simp only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 2)=4 by decide,nsmul_eq_mul,Nat.cast_ofNat,Finset.mul_sum]

theorem largest_frequency (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ub : delta C≠128) (one : D.nConst=1) :
    ∃ ξ : Word 2, ξ≠0 ∧ 19≤(D.group (dotHom ξ)).card ∧ (D.group (dotHom ξ)).card≤28 := by
  let n := fun ξ : Word 2 => (D.group (dotHom ξ)).card
  have zero : dotHom (0:Word 2)=0 := (dotHom_eq_zero _).mpr rfl
  have g : n 0=1 := by change (D.group (dotHom 0)).card=1; rw [zero]; exact one
  have total := D.two_group_total
  change (∑ ξ,n ξ)=57 at total
  rw [sum_four,g] at total
  have minw (u:Word 2) (nz:u≠0) : 28≤wt (D.word 0 u).val := by
    have q := singular_radical_of_unbalanced hk ev ub (D.root u)
    have w := hd _ (D.word 0 u).property (fun e => nz (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp (Subtype.ext e))))
    have e := ev (D.word 0 u)
    unfold halfBit at q; rw [ZMod.natCast_eq_zero_iff] at q; change 2∣wt (D.word 0 u).val/2 at q
    change 26≤wt (D.word 0 u).val at w; omega
  have w (u:Word 2) (nz:u≠0) := (D.two_root_weight_sum u) ▸ minw u nz
  have a := w r01 (by decide); have b := w r10 (by decide); have c := w r11 (by decide)
  rw [sum_four] at a b c
  change 28≤n 0*0+n r01*1+n r10*0+n r11*1 at a
  change 28≤n 0*0+n r01*0+n r10*1+n r11*1 at b
  change 28≤n 0*0+n r01*1+n r10*1+n r11*0 at c
  rcases (show 19≤n r01 ∨ 19≤n r10 ∨ 19≤n r11 by omega) with h|h|h
  · exact ⟨r01,by decide,h,by change n r01≤28; omega⟩
  · exact ⟨r10,by decide,h,by change n r10≤28; omega⟩
  · exact ⟨r11,by decide,h,by change n r11≤28; omega⟩

theorem one_square (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val) (hf : full C)
    (ell : delta C=144) (dim : Module.finrank F (radical C)=2) (one : D.nConst=1) :
    4*(∑ z:Word 6,((D.aConst z:ℤ)+2*(D.qBase z).val)^2)≤832 := by
  obtain ⟨p,sp⟩ := Finset.card_eq_one.mp one
  have pm : p∈D.group 0 := by rw [sp]; simp
  have rest := (Finset.mem_filter.mp pm).2
  have sel : Marks.marked C p := by
    have sm : p∈Marks.selected C := Marks.marked_group D dim ▸ pm
    exact (Finset.mem_filter.mp sm).2
  have evalp (z u) : (D.word z u).val p=D.phase p z := by rw [D.eval,rest]; simp
  have a (z) : D.aConst z=(D.phase p z).val := by simp [aConst,sp]
  have base := D.q_descends hk ev (by omega)
  have g := D.plane_sums (fun x:C => Marks.chi x) (fun z => sign (D.qBase z))
    (fun z u => congrArg sign (base z u))
  rw [show (∑ x:C,Marks.chi x)=32 by rw [show (∑ x:C,Marks.chi x)=_ from code_sign hk ev,ell]; decide] at g
  have p0 := char_sum (column C p)
  rw [if_neg (hf p)] at p0
  have pc := D.plane_sums (fun x:C => sign (x.val p)) (fun z => sign (D.phase p z)) (fun z u => congrArg sign (evalp z u))
  change (∑ x:C,sign (x.val p))=0 at p0
  rw [p0] at pc
  have twist := Marks.weighted_column hk ev (by omega) p
  rw [if_pos sel,show Marks.gamma C=32 by rw [Marks.gamma,ell]; decide] at twist
  let cross := fun z => sign (D.phase p z)*sign (D.qBase z)
  have mix := D.plane_sums (fun x:C => sign (x.val p)*Marks.chi x) cross
    (fun z u => by simp only [Marks.chi,evalp,base,cross])
  rw [mix] at twist
  have bi : Marks.chi (Marks.rep C p)≤1 := (by decide : ∀ b:F,sign b≤1) _
  have row (z:Word 6) : 4*((D.aConst z:ℤ)+2*(D.qBase z).val)^2=
      14-6*sign (D.phase p z)-12*sign (D.qBase z)+4*cross z := by
    rw [a]; exact (by decide : ∀ b c:F,4*((b.val:ℤ)+2*c.val)^2=14-6*sign b-12*sign c+4*(sign b*sign c)) _ _
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => row z)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul] at s
  norm_num1 at s
  linarith only [s,g,pc,twist,bi]

theorem one_impossible_144 (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=144)
    (dim : Module.finrank F (radical C)=2) : D.nConst≠1 := by
  intro one
  obtain ⟨ξ,ne,lo,up⟩ := D.largest_frequency hk hd ev (by omega) one
  let v (z:Word 6) := (D.aConst z:ℤ)+2*(D.qBase z).val
  have h (z:Word 6) : (∑ u,D.ht z u)=v z := by
    have e := D.heights_plane hk ev (by omega) z; rw [one] at e; dsimp [v]; omega
  have cap := Finset.sum_le_sum (s:=Finset.univ.erase (0:Word 6)) (fun z hz =>
    D.signed_bound hk hd ev (by omega) z (Finset.mem_erase.mp hz).1 ξ ne)
  rw [D.signed_energy hi] at cap
  simp_rw [h] at cap
  have ext := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset (0:Word 6) Finset.univ)
    (f:=fun z => 4*(v z)^2) (fun z _ _ => mul_nonneg (by decide) (sq_nonneg _))
  simp only [←Finset.mul_sum] at ext cap
  have upper := D.one_square hk ev hf ell dim one
  change 4*(∑ z,(v z)^2)≤832 at upper
  let n : ℤ := (D.group (dotHom ξ)).card
  have min : 19≤n := by dsimp [n]; exact_mod_cast lo
  have max : n≤28 := by dsimp [n]; exact_mod_cast up
  change 64*n-n^2≤_ at cap
  nlinarith [mul_nonneg (sub_nonneg.mpr min) (show 0≤45-n by omega)]

end Binary57.Chart
