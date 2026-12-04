import Binary57.EllipticTen
import Binary57.TightCapacity
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic EdgeColor StarFrame
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57} {A:StarFrame C}

theorem frame_nine (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (small:(nonsing C).card≤10) (A:StarFrame C): (goods C).card≤9 := by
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
  have nine:=tight_capacity X rules H allowed
  have total:S.card+T.card=(goods C).card:=Finset.card_filter_add_card_filter_not _
  by_cases ex:T.Nonempty
  · obtain ⟨w,mw⟩:=ex; have triple:=J.opposite_count ev b T gt
    have nw:w∉S:=fun s=>(Finset.mem_filter.mp mw).2 (gs w s).2
    have a:=gt w mw; have tight:=bounds.2 w a.2.2 nw (fun x sx=>J.opposite_perp ev _ _ _ a.1 a.2.1 (gs _ sx).2)
    omega
  · have z:T=∅:=Finset.not_nonempty_iff_eq_empty.mp ex; rw [z,Finset.card_empty,add_zero] at total; omega

 
theorem elliptic_ten_exception (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (top:∀ x:C,wt x.val≤44):
    (nonsing C).card=8 ∨ ((nonsing C).card=10 ∧ (goods C).card=9):=by
  rcases elliptic_ten_cap hk hd ev hf hi ell hr top with a|a
  · exact Or.inl a
  · refine Or.inr ⟨a,?_⟩
    have near:=good_almost hk hd ev hf hi top
    by_contra! bad
    obtain ⟨A⟩:=frame_at_ten hk hd ev hi hr (by omega)
    have cap:=frame_nine hk hd ev hf hi ell hr (by omega) A; omega
end Binary57.Marks
