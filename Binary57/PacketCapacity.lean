import Binary57.CutPackets
namespace Binary57.EdgeColor
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
def Rules (X:Finset Point) (limit:Nat:=2):Prop:=
  (∀ T⊆X,(∀ i∈T,∀ j∈T,orthBit i j=false) → T.card≤2) ∧
  (∀ a∈X,∀ b∈X,orthBit a b=true → ∀ T⊆X,(∀ i∈T,orthBit i a=false ∧ orthBit i b=false) → T.card≤limit)
private theorem packet_bound (X:Finset Point) (ok:Rules X) (p:Packet) (check:p.check=true):
    (X∩p.points).card≤p.cost:=by
  cases p with
  | one a => exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp [Packet.points,Packet.cost])
  | perp l =>
    apply ok.1 _ Finset.inter_subset_left
    simp only [Packet.check,List.all_eq_true] at check
    intro i mi j mj
    have a:i∈l:=List.mem_toFinset.mp (Finset.mem_inter.mp mi).2
    have b:j∈l:=List.mem_toFinset.mp (Finset.mem_inter.mp mj).2
    simpa using check i a j b
  | fork a b x y z =>
    let U:Finset Point:={a,b,x,y,z}
    have size:U.card≤5:=by
      have e1:=Finset.card_insert_le a ({b,x,y,z}:Finset Point)
      have e2:=Finset.card_insert_le b ({x,y,z}:Finset Point)
      have e3:=Finset.card_insert_le x ({y,z}:Finset Point)
      have e4:=Finset.card_insert_le y ({z}:Finset Point)
      simp only [Finset.card_singleton] at e4
      change (insert a ({b,x,y,z}:Finset Point)).card≤5; omega
    have neq:¬ U⊆X:=by
      intro contain
      have a1:a∈X:=contain (by simp [U]); have b1:b∈X:=contain (by simp [U])
      let T:Finset Point:={x,y,z}
      have sub:T⊆X:=by intro u m; apply contain; simp_all [U,T]
      simp only [Packet.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
      have ij:=check.1.1
      have count:=ok.2 a a1 b b1 check.1.2 T sub (by
        intro u mu; have m:u∈[x,y,z]:=by simpa [T] using mu
        simpa using check.2 u m)
      have three:T.card=3:=by simp [T,ij.1,ij.2.1,ij.2.2]
      omega
    have strict: X∩U ⊂ U:=Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,fun e=>neq (e ▸ Finset.inter_subset_left)⟩
    have cap:=Finset.card_lt_card strict
    change (X∩U).card≤4; omega

private def coverFor (X:Finset Point):List Packet→Finset Point
| []=>∅
| p::ps=>(X∩p.points)∪coverFor X ps

theorem sum_cover (X:Finset Point) (pack:List Packet) (cost:Packet→Nat) (cap:∀ p∈pack,(X∩p.points).card≤cost p)
    (cover:∀ i∈X,∃ p∈pack,i∈p.points):X.card≤(pack.map cost).sum:=by
  have bound (ps:List Packet) (pc:∀ p∈ps,(X∩p.points).card≤cost p):(coverFor X ps).card≤(ps.map cost).sum:=by
    induction ps with
    | nil => simp [coverFor]
    | cons p ps ih =>
      change ((X∩p.points)∪coverFor X ps).card≤cost p+(ps.map cost).sum
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (pc p (by simp))
        (ih (fun q m=>pc q (List.mem_cons_of_mem p m))))
  have hit (ps:List Packet) {i:Point} (mi:i∈X) (m:∃ p∈ps,i∈p.points):i∈coverFor X ps:=by
    induction ps with
    | nil => simp at m
    | cons p ps ih =>
      obtain ⟨v,mv,hv⟩:=m; rcases List.mem_cons.mp mv with e|e
      · subst v; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mi,hv⟩)
      · exact Finset.mem_union_right _ (ih ⟨_,e,hv⟩)
  have sub:X⊆coverFor X pack:=fun i mi=>hit _ mi (cover i mi)
  exact (Finset.card_le_card sub).trans (bound _ cap)

theorem capacity (X:Finset Point) (ok:Rules X) (h:Point) (row:PacketRow h) (allow:∀ i∈X,eligible h i=true):X.card≤10:=by
  exact (sum_cover X (packs h) Packet.cost (fun p m=>packet_bound _ ok p (row.2.1 p m)) (fun i mi=>row.1 i (allow i mi))).trans row.2.2
end Binary57.EdgeColor
