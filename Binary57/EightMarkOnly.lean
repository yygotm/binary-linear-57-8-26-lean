import Binary57.TenException
import Binary57.SideCapacity
import Binary57.RamseyNine
import Binary57.OppositeTwo
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic EdgeColor StarFrame
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57} {A:StarFrame C}

theorem frame_eight (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (small:(nonsing C).card≤10) (A:StarFrame C): (goods C).card≤8 := by
  obtain ⟨e,q⟩:=A.W_coordinates hk ev hr ell
  let J:Axes A:=⟨e,q⟩
  obtain ⟨h,rep⟩:=shift_for_goods hk ev hr
  obtain ⟨b,cover⟩:=J.common_axis hk ev hr
  let S:=(goods C).filter (fun x=>Axes.axis b (J.t x))
  let T:=(goods C).filter (fun x=>¬Axes.axis b (J.t x))
  have gs (x:C) (m:x∈S):x∈goods C ∧ Axes.axis b (J.t x):=Finset.mem_filter.mp m
  have gt (x:C) (m:x∈T):A.projection x=0 ∧ Axes.axis (!b) (J.t x) ∧ GoodWord x:=by
    obtain ⟨inc,n⟩:=Finset.mem_filter.mp m; have s:=(cover x inc).resolve_left n
    exact ⟨s.1,s.2,in_goods inc⟩
  obtain ⟨label,law⟩:=sector_label ev J h rep b S gs
  have bounds:=six_class_cap hk hd ev hi hr S (fun x mx=>in_goods (gs x mx).1) label law
  obtain ⟨X,H,sz,rules,allowed⟩:=sector_rules hk hd ev hf hi ell hr 1 (by omega) J h rep b S gs
  have nine:=side_capacity X rules H allowed
  have total:S.card+T.card=(goods C).card:=Finset.card_filter_add_card_filter_not _
  by_cases ex:T.Nonempty
  · obtain ⟨w,mw⟩:=ex; have triple:=J.opposite_two ev b T h (fun x m=>⟨(gt _ m).1,(gt _ m).2.1,rep x (Finset.mem_filter.mp m).1⟩)
    have nw:w∉S:=fun s=>(Finset.mem_filter.mp mw).2 (gs w s).2
    have a:=gt w mw; have tight:=bounds.2 w a.2.2 nw (fun x sx=>J.opposite_perp ev _ _ _ a.1 a.2.1 (gs _ sx).2)
    omega
  · have z:T=∅:=Finset.not_nonempty_iff_eq_empty.mp ex; rw [z,Finset.card_empty,add_zero] at total; omega

 
theorem elliptic_eight_marks (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (top:∀ x:C,wt x.val≤44):
    (nonsing C).card=8:=by
  rcases elliptic_ten_exception hk hd ev hf hi ell hr top with a|⟨k,g⟩
  · exact a
  · obtain ⟨A⟩:=nine_good_frame hk hd ev hi hr g
    have cap:=frame_eight hk hd ev hf hi ell hr (by omega) A; omega
end Binary57.Marks
