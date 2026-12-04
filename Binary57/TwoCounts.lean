import Binary57.TwoLayers
namespace Binary57.BalancedChart
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {C : BinaryCode 57} (D : BalancedChart C)

theorem W00 : D.W 0 0=0 := by change wt (D.coords (0:Word 6 × Word 2)).val=0; simp [wt]

theorem T00 : D.T 0 0= -7 := by
  change height (D.coords (0:Word 6 × Word 2)).val= -7
  simp [height,halfBit]

theorem m_ne_three (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128)
    (dim : Module.finrank F (radical C)=2) : D.m≠3 := by
  intro m
  have wide := D.height_on_six ev dim
  obtain ⟨z,hz,ne⟩ := Finset.exists_mem_ne (by omega : 1<(supp (fun z => heightParity (D.word z 0).val)).card) 0
  have nz := mem_supp.mp hz
  have one : D.T z 0%2=1 := by
    by_contra! he
    change (D.T z 0:F)≠0 at nz
    exact nz ((ZMod.intCast_zmod_eq_zero_iff_dvd (D.T z 0) 2).mpr (by omega))
  have low (u : Word 2) : 1≤D.T z u := by
    have p := D.constant_parity hk hd ev top balanced z u
    have t := (D.nonzero_heights hd ev top ne u).1; omega
  have tot := D.sum_heights ev z
  rw [sum_four] at tot
  have := D.a_le z
  have a := low 0; have b := low r01; have d := low r10; have f := low r11
  omega

theorem root_spectrum (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128) (dim : Module.finrank F (radical C)=2) :
    (D.W 0 r01=32 ∨ D.W 0 r01=40) ∧ (D.W 0 r10=30 ∨ D.W 0 r10=38) ∧
    (D.W 0 r11=30 ∨ D.W 0 r11=38) := by
  have nons (u : Word 2) (hu : u 0=1) : D.W 0 u=30 ∨ D.W 0 u=38 := by
    apply nonsingular_root_weights hk hd ev (D.root u) _ (top _)
    have eta := congrArg ZMod.val ((D.eta u).trans hu)
    simp only [halfBit,ZMod.val_natCast,ZMod.val_one] at eta
    have par := ev (D.coords (0,u))
    change 2 ∣ hammingNorm (D.coords (0,u)).val at par
    change hammingNorm (D.coords (0,u)).val%4=2; omega
  refine ⟨?_,nons r10 (by decide),nons r11 (by decide)⟩
  let c := D.word 0 r01
  have hn : c≠0 := by
    intro h
    have he := D.coords.map_eq_zero_iff.mp h
    exact (by decide : r01≠0) (congrArg Prod.snd he)
  have lo := hd _ c.property (fun h => hn (Subtype.ext h))
  have hq : halfBit c.val=0 := D.eta r01
  have ht := four_height (ev c)
  rw [hq,ZMod.val_zero] at ht
  have par := D.constant_parity hk hd ev top balanced 0 r01
  rw [D.T00] at par
  change height c.val%2= -7%2 at par
  have ub := top c
  have poss : wt c.val=32 ∨ wt c.val=40 ∨ wt c.val=48 := by
    change hammingNorm c.val≤48 at ub
    change hammingNorm c.val=32 ∨ hammingNorm c.val=40 ∨ hammingNorm c.val=48
    omega
  rcases poss with e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · exfalso
    have hsum := D.sum_weights 0
    rw [sum_four,D.W00,D.a_zero] at hsum
    have h₁:=nons r10 (by decide)
    have h₂:=nons r11 (by decide)
    change D.W 0 r01=48 at e
    exact D.m_ne_three hk hd ev top balanced dim (by omega)

theorem m_seven_or_eleven (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128)
    (dim : Module.finrank F (radical C)=2) :
    D.m=7 ∨ D.m=11 := by
  have hsum := D.sum_weights 0
  rw [sum_four,D.W00,D.a_zero] at hsum
  obtain ⟨a,b,c⟩ := D.root_spectrum hk hd ev top balanced dim
  have m := D.m_ne_three hk hd ev top balanced dim
  omega
end Binary57.BalancedChart
