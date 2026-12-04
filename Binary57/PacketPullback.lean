import Binary57.EllipticTwelve
import Binary57.PacketCapacity
import Binary57.PacketRows
import Binary57.GoodCrossBound
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic StarFrame EdgeColor
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57} {A:StarFrame C}
theorem sector_rules (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (limit:Nat) (small:(nonsing C).card<3*(limit+1)+5) (J:Axes A) (h:C) (ones:∀ c∈goods C,dot h.val c.val=1)
    (b:Bool) (S:Finset C) (good:∀ c∈S,c∈goods C ∧ Axes.axis b (J.t c)):
    ∃ (X:Finset Point) (H:Point),X.card=S.card ∧ Rules X limit ∧ ∀ i∈X,eligible H i=true:=by
  let I (c:C):Point:=EdgeColor.id (J.state b c)
  let X:=S.image I
  have inj:Set.InjOn I (S:Set C):=by intro c mc d md e; exact J.sector_inj b (good c mc).2 (good d md).2 (id_inj e)
  have decode (c d:C) (md:d∈S):orthBit (I c) (I d)=decide (dot c.val d.val=1):=by
    rw [J.sector_pair ev b c d (good d md).2]; exact table_bil _ _
  have allowed (i:Point) (m:i∈X):eligible (I h) i=true:=by
    obtain ⟨c,mc,rfl⟩:=Finset.mem_image.mp m
    have q:=J.sector_q ev b c (in_goods (good c mc).1) (good c mc).2
    unfold eligible; rw [decode h c mc,ones c (good c mc).1]; change ((qs[(EdgeColor.id (J.state b c)).val]! == 1) && true)=true
    rw [table_q,q]; decide
  let pre (T:Finset Point):Finset C:=S.filter (fun c=>I c∈T)
  have lift (T:Finset Point) (sub:T⊆X):T.card≤(pre T).card:=by
    have inc:T⊆(pre T).image I:=by
      intro i mi; obtain ⟨c,mc,rfl⟩:=Finset.mem_image.mp (sub mi)
      exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨mc,mi⟩,rfl⟩
    exact (Finset.card_le_card inc).trans Finset.card_image_le
  have zero (x y:C) (my:y∈S) (e:orthBit (I x) (I y)=false):dot x.val y.val=0:=by
    rw [decode _ _ my] at e; apply (Binary60.Low.bitCases _).resolve_right; intro p; simp [p] at e
  have val (T:Finset Point) {x:C} (mx:x∈pre T):x∈S ∧ I x∈T:=Finset.mem_filter.mp mx
  have rules:Rules X limit:=by
    constructor
    · intro T sub perp; apply (lift T sub).trans
      apply orthogonal_group_cap hk hd ev hi hr _ (fun x m=>in_goods (good x (val T m).1).1)
      exact fun x mx y my=>zero x y (val _ my).1 (perp _ (val _ mx).2 _ (val _ my).2)
    · intro i mi j mj ab T sub perp
      obtain ⟨x,mx,rfl⟩:=Finset.mem_image.mp mi; obtain ⟨y,my,rfl⟩:=Finset.mem_image.mp mj
      have xy:dot x.val y.val=1:=of_decide_eq_true ((decode x y my).symm.trans ab)
      have bd:=common_good_bound hk hd ev hf hi ell hr (good x mx).1 (good y my).1 xy (pre T)
        (fun z mz=>(good z (val T mz).1).1) (fun z mz=>zero z x mx (perp _ (val T mz).2).1)
        (fun z mz=>zero z y my (perp _ (val T mz).2).2)
      have sc:=lift T sub; omega
  exact ⟨X,I h,Finset.card_image_of_injOn inj,rules,allowed⟩

theorem sector_ten (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (small:(nonsing C).card≤13) (J:Axes A) (h:C) (ones:∀ c∈goods C,dot h.val c.val=1)
    (b:Bool) (S:Finset C) (good:∀ c∈S,c∈goods C ∧ Axes.axis b (J.t c)):S.card≤10:=by
  obtain ⟨X,H,sz,rules,ok⟩:=sector_rules hk hd ev hf hi ell hr 2 (by omega) J h ones b S good
  rw [←sz]; exact capacity X rules H (packet_complete H) ok
end Binary57.Marks
