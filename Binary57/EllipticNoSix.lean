import Binary57.SixUnitParity
import Binary57.EllipticFiveCuts
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57}

 
theorem elliptic_no_six (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) : (nonsing C).card≠6:=by
  intro six
  have lb:=good_almost hk hd ev hf hi top
  obtain ⟨S,sub,size⟩:=Finset.exists_subset_card_eq (show 5≤(goods C).card by omega)
  obtain ⟨a,ma,b,mb,ab,orth⟩:=six_five_edge hk hd ev hf hi ell hr six S sub size
  let T:=(S.erase a).erase b
  have bmem:b∈S.erase a:=Finset.mem_erase.mpr ⟨Ne.symm ab,mb⟩
  have card:T.card=3:=by have x:=Finset.card_erase_add_one ma; have y:=Finset.card_erase_add_one bmem; change ((S.erase a).erase b).card=3; omega
  have props {x:C} (m:x∈T):x≠a ∧ x≠b ∧ x∈goods C:=by
    obtain ⟨xb,xr⟩:=Finset.mem_erase.mp m; obtain ⟨xa,ms⟩:=Finset.mem_erase.mp xr
    exact ⟨xa,xb,sub ms⟩
  have separated {u v x:C} (gu:u∈goods C) (gv:v∈goods C) (gx:x∈goods C) (vu:v≠u) (xu:x≠u) (xv:x≠v)
      (uv:dot u.val v.val=0):dot u.val x.val=1:=by
    apply (Binary60.Low.bitCases _).resolve_left; intro bad
    have small:=six_degree_one hk hd ev hf hi ell hr six gu
    apply xv; exact Finset.card_le_one.mp small x (Finset.mem_filter.mpr ⟨gx,xu,bad⟩) v (Finset.mem_filter.mpr ⟨gv,vu,uv⟩)
  have exterior {x:C} (m:x∈T):dot a.val x.val=1 ∧ dot b.val x.val=1:=by
    obtain ⟨xa,xb,g⟩:=props m
    exact ⟨separated (sub ma) (sub mb) g (Ne.symm ab) xa xb orth,
       separated (sub mb) (sub ma) g ab xb xa ((dot_comm _ _).trans orth)⟩
  obtain ⟨u,mu⟩:=Finset.card_pos.mp (show 0<T.card by omega)
  have rest:(T.erase u).card=2:=by have s:=Finset.card_erase_add_one mu; omega
  obtain ⟨v,mv,w,mw,vw⟩:=Finset.one_lt_card.mp (show 1<(T.erase u).card by omega)
  obtain ⟨vu,vT⟩:=Finset.mem_erase.mp mv; obtain ⟨wu,wT⟩:=Finset.mem_erase.mp mw
  have outside:∃ x∈T,∃ y∈T,x≠y ∧ dot x.val y.val=1:=by
    rcases Binary60.Low.bitCases (dot u.val v.val) with bad|good
    · exact ⟨u,mu,w,wT,Ne.symm wu,separated (props mu).2.2 (props vT).2.2 (props wT).2.2 vu wu (Ne.symm vw) bad⟩
    · exact ⟨u,mu,v,vT,Ne.symm vu,good⟩
  obtain ⟨x,mx,y,my,_,xy⟩:=outside
  have ex:=exterior mx; have ey:=exterior my; have py:=props my
  have impossible:=six_unit_triple hk hd ev hf hi ell hr six x a b y ((dot_comm _ _).trans ex.1)
      ((dot_comm _ _).trans ex.2) xy (props mx).2.2 (sub ma) (sub mb) py.2.2 ab (Ne.symm py.1) (Ne.symm py.2.1)
  rw [Submodule.coe_add,Submodule.coe_add,dot_add_left,dot_add_right,dot_add_right,Symplectic.alternating ev a,
    dot_comm b.val a.val,orth,ey.1,ey.2] at impossible
  exact (by decide : ¬((0:F)+1+(0+1)=1)) impossible

theorem elliptic_mark_range (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) :
    8≤(nonsing C).card ∧ (nonsing C).card≤22 ∧ 2∣(nonsing C).card := by
  have lo:=elliptic_positive_range hk hd ev hf hi ell hr top; have no:=elliptic_no_six hk hd ev hf hi ell hr top
  exact ⟨by omega,lo.2⟩
end Binary57.Marks
