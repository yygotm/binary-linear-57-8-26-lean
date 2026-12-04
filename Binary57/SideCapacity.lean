import Binary57.SideRows
import Binary57.TightCapacity
namespace Binary57.EdgeColor
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
private theorem opposite_side {X A B:Finset Point} (law:SideLaw A B) (ok:Rules X 1)
    (two:2≤(X∩A).card):(X∩B).card≤3:=by
  obtain ⟨i,mi,j,mj,ij⟩:=Finset.one_lt_card.mp (show 1<(X∩A).card by omega)
  obtain ⟨xi,ai⟩:=Finset.mem_inter.mp mi; obtain ⟨xj,aj⟩:=Finset.mem_inter.mp mj
  let T:=(X∩B).filter (fun z=>orthBit z i=false ∧ orthBit z j=false)
  let f (u:Point):=B.filter (fun z=>orthBit z u=true)
  have one:T.card≤1:=ok.2 i xi j xj (law.2.1 i ai j aj ij) T (Finset.filter_subset .. |>.trans Finset.inter_subset_left)
    (fun z mz=>(Finset.mem_filter.mp mz).2)
  have incl:X∩B⊆T∪(f i∪f j):=by
    intro z mz; by_cases p:orthBit z i=true
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp mz).2,p⟩))
    · by_cases q:orthBit z j=true
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp mz).2,q⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mz,by simpa using p,by simpa using q⟩)
  have a:(f i).card≤1:=law.2.2 i ai; have b:(f j).card≤1:=law.2.2 j aj
  have c:=Finset.card_le_card incl; have d:=Finset.card_union_le T (f i∪f j); have e:=Finset.card_union_le (f i) (f j); omega
theorem side_capacity (X:Finset Point) (ok:Rules X 1) (h:Point) (allow:∀ i∈X,eligible h i=true):X.card≤8:=by
  rcases side_complete h with cheap|⟨cover,ab,ba⟩
  · have row:=tight_complete h
    exact (sum_cover X (tights h) tightCost (fun p m=>tight_piece _ ok p (row.2.1 p m)) (fun i mi=>row.1 _ (allow i mi))).trans cheap
  · let A:=sideA h; let B:=sideB h
    have sub:X⊆(X∩A)∪(X∩B):=by
      intro z mz; rcases Finset.mem_union.mp (cover z (allow z mz)) with a|b
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mz,a⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨mz,b⟩)
    have u:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have x:(X∩A).card≤6:=(Finset.card_le_card Finset.inter_subset_right).trans ab.1
    have y:(X∩B).card≤6:=(Finset.card_le_card Finset.inter_subset_right).trans ba.1
    by_cases low:2≤(X∩A).card
    · by_cases high:2≤(X∩B).card
      · have aa:=opposite_side (X:=X) (A:=A) (B:=B) ab ok low; have bb:=opposite_side (X:=X) (A:=B) (B:=A) ba ok high; omega
      · omega
    · omega
end Binary57.EdgeColor
