import Binary57.EdgeColorAll
import Binary57.ColorCounting
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic EdgeColor StarFrame
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57} {A:StarFrame C}

theorem sector_label (ev:∀ x:C,2∣wt x.val) (J:Axes A) (h:C) (ones:∀ c∈goods C,dot h.val c.val=1)
    (b:Bool) (S:Finset C) (good:∀ c∈S,c∈goods C ∧ Axes.axis b (J.t c)):
    ∃ label:C→Fin 6,∀ x∈S,∀ y∈S,label x=label y → dot x.val y.val=0:=by
  let H:=EdgeColor.id (J.state b h)
  let I (c:C):Fin 64:=EdgeColor.id (J.state b c)
  have ok (c:C) (mc:c∈S):eligible H (I c)=true:=by
    have g:=good c mc; have q:=J.sector_q ev b c (in_goods g.1) g.2
    have one:bil (J.state b h) (J.state b c)=1:=(J.sector_pair ev _ _ _ g.2).symm.trans (ones c g.1)
    change (qs[(EdgeColor.id (J.state b c)).val]! == 1 && orthBit (EdgeColor.id (J.state b h)) (EdgeColor.id (J.state b c)))=true
    rw [table_q,table_bil,q,one]; decide
  have assigns (u:S):∃ g:Fin 6,∃ j:Fin 4,atCell H g j=(I u.val).val:=(all_cuts H).1 _ (ok _ u.property)
  choose g j atJ using assigns
  let label (x:C):Fin 6:=if m:x∈S then g ⟨x,m⟩ else 0
  refine ⟨label,fun x mx y my e=>?_⟩
  let X:S:=⟨x,mx⟩; let Y:S:=⟨y,my⟩
  have eq:g X=g Y:=by simpa only [label,dif_pos mx,dif_pos my] using e
  have ix:=atJ X; have iy:=atJ Y; rw [←eq] at iy
  have z:=(all_cuts H).2 (g X) (j X) (j Y)
  have zero:=z (ix.trans_lt (I x).isLt) (iy.trans_lt (I y).isLt)
  have xx:(⟨atCell H (g X) (j X)%64,Nat.mod_lt _ (by decide)⟩:Fin 64)=I x:=Fin.ext (by rw [ix]; exact Nat.mod_eq_of_lt (I x).isLt)
  have yy:(⟨atCell H (g X) (j Y)%64,Nat.mod_lt _ (by decide)⟩:Fin 64)=I y:=Fin.ext (by rw [iy]; exact Nat.mod_eq_of_lt (I y).isLt)
  rw [xx,yy] at zero
  apply (Binary60.Low.bitCases _).resolve_right; intro one
  have a:bil (J.state b x) (J.state b y)=1:=(J.sector_pair ev _ _ _ (good y my).2).symm.trans one
  change orthBit (EdgeColor.id (J.state b x)) (EdgeColor.id (J.state b y))=false at zero
  rw [table_bil,a] at zero; contradiction

theorem frame_good_bound (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (A:StarFrame C): (goods C).card≤12 := by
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
  have total:S.card+T.card=(goods C).card:=Finset.card_filter_add_card_filter_not _
  by_cases ex:T.Nonempty
  · obtain ⟨w,mw⟩:=ex; have triple:=J.opposite_count ev b T gt
    have nw:w∉S:=fun s=>(Finset.mem_filter.mp mw).2 (gs w s).2
    have a:=gt w mw; have tight:=bounds.2 w a.2.2 nw (fun x sx=>J.opposite_perp ev _ _ _ a.1 a.2.1 (gs _ sx).2)
    omega
  · have z:T=∅:=Finset.not_nonempty_iff_eq_empty.mp ex; rw [z,Finset.card_empty,add_zero] at total; omega

theorem elliptic_twelve_cap (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (top:∀ x:C,wt x.val≤44):
    (nonsing C).card=8 ∨ (nonsing C).card=10 ∨ (nonsing C).card=12:=by
  obtain ⟨lower,_,even⟩:=elliptic_mark_range hk hd ev hf hi ell hr top
  have approx:=good_almost hk hd ev hf hi top
  by_cases many:10≤(goods C).card
  · obtain ⟨A⟩:=frame_at_ten hk hd ev hi hr many
    have cap:=frame_good_bound hk hd ev hi ell hr A; omega
  · omega
end Binary57.Marks
