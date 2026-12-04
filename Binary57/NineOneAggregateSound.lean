import Binary57.NineOneAggregate
namespace Binary57.NineOneAggregate
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem part4_complete {q v a i j k l:ℕ} (order:i≤j ∧ j≤k ∧ k≤l)
    (sum:i+j+k+l=a) (bound:8*(l:ℤ)≤20+4*(q:ℤ)+2*(a:ℤ)-(v:ℤ)) :
    [i,j,k,l]∈part4 q v a := by
  let cap:ℤ:=(20+(4*q:ℕ)+(2*a:ℕ)-(v:ℤ))/8
  have hi:l≤cap.toNat:=by
    have r:(l:ℤ)≤cap:=by
      unfold cap
      push_cast
      omega
    omega
  unfold part4
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
  rw [show a-i-j-k=l by omega,if_pos ⟨order.1,order.2.1,order.2.2,hi,sum⟩]
  exact List.mem_singleton.mpr rfl

theorem option_complete (r:Row) (a b:ℕ) (hsum:a+b=r.v) (ord:b≤a)
    (legalGap:a-b∈r.mags) (x y:List ℕ) (xok:x∈part4 r.q r.v a)
    (yok:y∈part4 r.q r.v b) (h:oddCount (x++y)∈r.odd)
    (d:r.evenRank=true → oddCount (x++y)%4=0) :
    rowTotals r (a-b) (x++y)∈options r := by
  unfold options
  rw [List.mem_eraseDups]
  refine List.mem_flatMap.mpr ⟨a-b,legalGap,?_⟩
  rw [if_pos (show a-b≤r.v ∧ (r.v-(a-b))%2=0 by omega)]
  simp only
  rw [show (r.v+(a-b))/2=a by omega,show (r.v-(a-b))/2=b by omega]
  refine List.mem_flatMap.mpr ⟨x,xok,?_⟩
  exact List.mem_filterMap.mpr ⟨y,yok,if_pos ⟨h,d⟩⟩

theorem dedup_complete (x:Totals) (L:List Totals) (m:x∈L):x∈dedup L := by
  unfold dedup
  exact List.mem_eraseDups.mpr m

theorem append_complete (L:List Totals) (r:Row) (x y:Totals) (hx:x∈L) (hy:y∈options r):
    plus x y∈appendRows L r := by
  exact dedup_complete _ _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)

inductive PickTotals : List Row → Totals → Totals → Prop
  | nil (x:Totals) : PickTotals [] x x
  | cons (r:Row) (rs:List Row) (a b c:Totals) (h:b∈options r)
      (rest:PickTotals rs (plus a b) c):PickTotals (r::rs) a c

theorem PickTotals.complete {rs a c} (h:PickTotals rs a c) (L:List Totals) (hL:a∈L) :
    c∈rs.foldl appendRows L := by
  induction h generalizing L with
  | nil => exact hL
  | cons r _ a b _ h _ ih =>
    exact ih _ (append_complete L r a b hL h)

theorem spectra_complete (t:Fin 2) (period:Bool) (d:ℕ) (rows:List Row)
    (model:(period,d,rows)∈types t) (he:PickTotals rows empty x) (E:ℕ) (e:E<5)
    (A:List ℕ) (ok:distribution period d E x=some A) : A∈spectra t := by
  unfold spectra
  rw [List.mem_eraseDups]
  apply List.mem_flatMap.mpr
  refine ⟨(period,d,rows),model,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,he.complete [empty] (by simp),?_⟩
  exact List.mem_filterMap.mpr ⟨E,List.mem_range.mpr e,ok⟩

end Binary57.NineOneAggregate
