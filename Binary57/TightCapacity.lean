import Binary57.PacketCapacity
import Binary57.TightRows
namespace Binary57.EdgeColor
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
theorem tight_piece (X:Finset Point) (ok:Rules X 1) (p:Packet) (v:tightCheck p=true):
    (X∩p.points).card≤tightCost p:=by
  cases p with
  | one a=>exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp [Packet.points,tightCost])
  | perp l=>
    apply ok.1 _ Finset.inter_subset_left
    simp only [tightCheck,Packet.check,List.all_eq_true] at v
    intro i mi j mj
    simpa using v i (List.mem_toFinset.mp (Finset.mem_inter.mp mi).2) j (List.mem_toFinset.mp (Finset.mem_inter.mp mj).2)
  | fork a b x y z=>
    simp only [tightCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
    obtain ⟨⟨⟨ne,ze⟩,ab⟩,pairs⟩:=v; subst z
    let U:Finset Point:={a,b,x,y}
    have size:U.card≤4:=by
      have e1:=Finset.card_insert_le a ({b,x,y}:Finset Point); have e2:=Finset.card_insert_le b ({x,y}:Finset Point)
      have e3:=Finset.card_insert_le x ({y}:Finset Point); simp only [Finset.card_singleton] at e3
      change (insert a ({b,x,y}:Finset Point)).card≤4; omega
    have missing:¬ U⊆X:=by
      intro sub
      let T:Finset Point:={x,y}
      have t:T⊆X:=by intro u mu; apply sub; simp_all [U,T]
      have bd:=ok.2 a (sub (by simp [U])) b (sub (by simp [U])) ab T t (by
        intro i mi
        have m:i∈[x,y]:=by simpa [T] using mi
        simpa using pairs i m)
      have two:T.card=2:=by simp [T,ne]
      omega
    have strict:X∩U ⊂ U:=Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,fun e=>missing (e ▸ Finset.inter_subset_left)⟩
    have h:=Finset.card_lt_card strict
    simpa [Packet.points,tightCost,U] using (show (X∩U).card≤3 by omega)
theorem tight_capacity (X:Finset Point) (ok:Rules X 1) (h:Point) (allow:∀ i∈X,eligible h i=true):X.card≤9:=by
  have row:=tight_complete h
  exact (sum_cover X (tights h) tightCost (fun p m=>tight_piece _ ok p (row.2.1 p m))
    (fun i mi=>row.1 i (allow i mi))).trans row.2.2
end Binary57.EdgeColor
