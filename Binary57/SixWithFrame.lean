import Binary57.SevenGood
namespace Binary57.Marks.StarFrame
open Binary58 BinaryBasics CodeArithmetic EdgeColor
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
variable {C:BinaryCode 57} (A:StarFrame C)

private theorem thin (w:Word 2) (v:State) (n:(denseStates w).card=6)
    (q:EdgeColor.chi v=1) (cut:bil ((fun _=>1),w) v=1) (small:wt (pattern v.1)≤1) :
    ((denseStates w).filter (fun z=>bil v z=1)).card ≤ 1 := by
  revert w v; decide +kernel

include A in
 
theorem six_with_frame (hk : rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell : delta C=120)
    (hr : Module.finrank F (radical C)=0) (k:(nonsing C).card=8) : (goods C).card≤6 := by
  by_contra! lower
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
  have parts:=Finset.card_filter_add_card_filter_not (s:=goods C) (fun x=>wt (A.contacts x)≤1)
  have sp:=A.sparse_contacts hk hd ev hf hi ell hr k
  have den:=A.dense_contacts hk ev ell hr
  change _+S.card=_ at parts; change S.card≤6 at den
  have six : S.card=6 := by omega
  obtain ⟨v,mv⟩:=Finset.card_pos.mp (show 0<((goods C).filter (fun x=>wt (A.contacts x)≤1)).card by omega)
  obtain ⟨gv,sv⟩:=Finset.mem_filter.mp mv
  let U:=S.filter (fun z=>dot v.val z.val=0)
  have subs:U⊆neighbors (markedWords C) v := by
    intro z mz; obtain ⟨ms,zz⟩:=Finset.mem_filter.mp mz
    obtain ⟨gz,big⟩:=Finset.mem_filter.mp ms
    have ne:z≠v := fun e=>big (e ▸ sv)
    exact Finset.mem_filter.mpr ⟨all_good_mem gz, by simpa [ne,zz,eq_comm]⟩
  have cap0:=Finset.card_le_card subs
  have cap1:=good_degree_cap hk hd ev hf hi ell hr _ gv
  rcases cover v gv with av|⟨vp,av⟩
  · let w:=Axes.half b (J.t h)
    have db:(denseStates w).card≤6 := by
      exact (by decide +kernel : ∀ t:Word 2,(denseStates t).card≤6) w
    have cb:=Finset.card_le_card sub; rw [Finset.card_image_of_injOn inj,six] at cb
    change 6≤(denseStates w).card at cb
    have eq:(denseStates w).card=6 := by omega
    have cut:= (J.sector_pair ev b h v av).symm.trans (rep _ gv)
    have sc:J.state b h=((fun _=>1),w):=Prod.ext coord rfl
    rw [sc] at cut
    have qv:=J.sector_q ev b v (in_goods gv) av
    have little:wt (pattern (J.state b v).1)≤1 := by change wt (pattern (A.projection v))≤1; rw [A.pattern_projection]; exact sv
    let T:=S.filter (fun z=>¬dot v.val z.val=0)
    have take:T.image (J.state b)⊆(denseStates w).filter (fun z=>bil (J.state b v) z=1) := by
      intro s ms; obtain ⟨y,my,rfl⟩:=Finset.mem_image.mp ms; obtain ⟨sy,non⟩:=Finset.mem_filter.mp my
      exact Finset.mem_filter.mpr ⟨sub (Finset.mem_image_of_mem _ sy),
        (J.sector_pair ev b v y (ax y sy)).symm.trans ((Binary60.Low.bitCases _).resolve_left non)⟩
    have up:=(Finset.card_le_card take).trans (thin w _ eq qv cut little)
    have injT:Set.InjOn (J.state b) (T:Set C):=fun x mx y my h=>inj (Finset.mem_filter.mp mx).1 (Finset.mem_filter.mp my).1 h
    rw [Finset.card_image_of_injOn injT] at up
    have split:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=>dot v.val z.val=0)
    change U.card+T.card=S.card at split; omega
  · have all:S⊆U:=fun z mz=>Finset.mem_filter.mpr ⟨mz,J.opposite_perp ev b v z vp av (ax z mz)⟩
    have le:=Finset.card_le_card all; omega
end Binary57.Marks.StarFrame
