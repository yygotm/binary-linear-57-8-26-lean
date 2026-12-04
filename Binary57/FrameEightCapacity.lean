import Binary57.EightGoodMass
namespace Binary57.Marks.StarFrame
open Binary58 BinaryBasics CodeArithmetic EdgeColor
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C : BinaryCode 57} (A : StarFrame C)

def contacts (x : C) : Word 4 := fun i => dot x.val (A.v i).val
def pattern (u : Word 4) : Word 4 := fun i => link i u

theorem pattern_projection (x : C) : pattern (A.projection x) = A.contacts x := by
  funext i
  change link i (inverseGram (A.contacts x)) = A.contacts x i
  exact (by decide +kernel : ∀ v : Word 4, ∀ j : Fin 4, link j (inverseGram v) = v j) _ _

theorem contact_large (i : Fin 4) : wt (A.contacts (A.v i)) = 3 := by
  have q : A.contacts (A.v i) = fun j => if i=j then 0 else 1 := funext (A.gram i)
  rw [q]
  exact (by decide : ∀ t : Fin 4, wt (fun j : Fin 4 => if t=j then 0 else 1) = 3) i

theorem distinct_axes : Function.Injective A.v := by
  intro i j h
  by_contra ne
  have p := A.gram i j
  rw [if_neg ne, h, A.gram j j, if_pos rfl] at p
  exact zero_ne_one p

private theorem two_misses : ∀ u v : Word 4, wt u ≤ 1 → wt v ≤ 1 →
    ∃ i j : Fin 4, i ≠ j ∧ u i=0 ∧ u j=0 ∧ v i=0 ∧ v j=0 := by decide +kernel

 
theorem sparse_contacts (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=120)
    (hr : Module.finrank F (radical C)=0) (k : (nonsing C).card=8) :
    ((goods C).filter (fun x => wt (A.contacts x) ≤ 1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x mx y my
  obtain ⟨gx,sx⟩:=Finset.mem_filter.mp mx
  obtain ⟨gy,sy⟩:=Finset.mem_filter.mp my
  by_contra ne
  obtain ⟨i,j,ij,xi,xj,yi,yj⟩:=two_misses _ _ sx sy
  change dot x.val (A.v i).val=0 at xi
  change dot x.val (A.v j).val=0 at xj
  change dot y.val (A.v i).val=0 at yi
  change dot y.val (A.v j).val=0 at yj
  rcases Binary60.Low.bitCases (dot x.val y.val) with zero|one
  · have nx : x ≠ A.v i := by intro e; rw [e,A.contact_large] at sx; omega
    have ny : y ≠ A.v i := by intro e; rw [e,A.contact_large] at sy; omega
    exact triangle_contra hk hd ev hi hr x y (A.v i) (in_goods gx) (in_goods gy)
      (in_goods (A.good i)) ne nx ny zero xi yi
  · let T : Finset C := {A.v i,A.v j}
    have casesT (z:C) (m:z∈T) : z=A.v i ∨ z=A.v j := by simpa [T] using m
    have sub : T⊆goods C := by
      intro z hz; rcases casesT z hz with rfl|rfl <;> apply A.good
    have leftZero (z:C) (hz:z∈T) : dot z.val x.val=0 := by
      rcases casesT z hz with eq|eq
      · rw [eq]; exact ((dot_comm _ _).trans xi)
      · rw [eq]; exact ((dot_comm _ _).trans xj)
    have rightZero (z:C) (hz:z∈T) : dot z.val y.val=0 := by
      rcases casesT z hz with eq|eq
      · rw [eq]; exact ((dot_comm _ _).trans yi)
      · rw [eq]; exact ((dot_comm _ _).trans yj)
    have cp := common_good_bound hk hd ev hf hi ell hr gx gy one T sub leftZero rightZero
    have two : T.card=2 := by simp [T, A.distinct_axes.ne ij]
    omega

def denseStates (w : Word 2) : Finset State := Finset.univ.filter fun s =>
  EdgeColor.chi s=1 ∧ bil ((fun _ => 1), w) s=1 ∧ 2 ≤ wt (pattern s.1)

private theorem dense_bound : ∀ w : Word 2, (denseStates w).card ≤ 6 := by decide +kernel

 
theorem dense_contacts (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val)
    (ell : delta C=120) (hr : Module.finrank F (radical C)=0) :
    ((goods C).filter (fun x => ¬wt (A.contacts x) ≤ 1)).card ≤ 6 := by
  obtain ⟨e,q⟩:=A.W_coordinates hk ev hr ell
  let J : Axes A := ⟨e,q⟩
  obtain ⟨h,rep⟩:=shift_for_goods hk ev hr
  obtain ⟨b,cover⟩:=J.common_axis hk ev hr
  let S := (goods C).filter (fun x => ¬wt (A.contacts x) ≤ 1)
  have coord : A.projection h = fun _=>1 := by
    have hh : A.contacts h = fun _=>1 := funext (fun i=>rep _ (A.good i))
    change inverseGram (A.contacts h)=_
    rw [hh]; decide
  have ax (x:C) (mx:x∈S) : Axes.axis b (J.t x) := by
    obtain ⟨gx,large⟩:=Finset.mem_filter.mp mx
    rcases cover x gx with c|⟨pc,_⟩
    · exact c
    · have eq:=A.pattern_projection x
      rw [pc] at eq
      exact False.elim (large (by rw [←eq]; decide))
  have inj : Set.InjOn (J.state b) (S:Set C) := fun x mx y my => J.sector_inj b (ax x mx) (ax y my)
  have sub : S.image (J.state b) ⊆ denseStates (Axes.half b (J.t h)) := by
    intro s ms
    obtain ⟨x,mx,rfl⟩:=Finset.mem_image.mp ms
    obtain ⟨gx,large⟩:=Finset.mem_filter.mp mx
    have pair := (J.sector_pair ev b h x (ax x mx)).symm.trans (rep _ gx)
    have sc : J.state b h = ((fun _=>1),Axes.half b (J.t h)) := Prod.ext coord rfl
    rw [sc] at pair
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,J.sector_q ev b _ (in_goods gx) (ax x mx),pair,?_⟩
    change 2 ≤ wt (pattern (A.projection x))
    rw [A.pattern_projection]; omega
  have ub := (Finset.card_le_card sub).trans (dense_bound _)
  rwa [Finset.card_image_of_injOn inj] at ub

include A in
theorem seven_with_frame (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=120)
    (hr : Module.finrank F (radical C)=0) (k : (nonsing C).card=8) : (goods C).card ≤ 7 := by
  have l:=A.sparse_contacts hk hd ev hf hi ell hr k
  have u:=A.dense_contacts hk ev ell hr
  have sum:=Finset.card_filter_add_card_filter_not (s:=goods C) (fun x=>wt (A.contacts x) ≤ 1)
  omega
end Binary57.Marks.StarFrame
