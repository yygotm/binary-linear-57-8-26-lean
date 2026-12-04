import Binary57.NineOnePairRealization
import Binary57.NineOneInsideHist
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks NineOneModes
open Binary57.NineOneAggregate (OutsideChart)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.constructorNameAsVariable false
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)
variable {c:C} {j:Fin 57} (T:RealizedPairs C c j)

noncomputable def reprSide (k:F) {C:BinaryCode 57} (p j:Fin 57):Finset C:=
  ((Binary58.half C j).erase 0).filter (fun x=>x.val p=k)

theorem point_marginal (x:C) (hx:x∈(Binary58.half C j).erase 0) (i:ℕ):
    (if (T.table x).low=i then (1:ℤ) else 0)+(if (T.table x).high=i then 1 else 0)=
      indexCount i x+indexCount i (x+c) := by
  have G (a:ℕ):(if a=i then (1:ℤ) else 0)=(if (a:ℤ)=i then 1 else 0):=by simp
  simp only [G]
  exact T.pair_values x hx (fun a b=>(if a=i then (1:ℤ) else 0)+(if b=i then 1 else 0))
    (fun _ _=>add_comm _ _)

theorem filtered_index_sum (ev:∀ x:C,2∣wt x.val) (k:F) (i:ℕ):
    M.sectionSum k (nonzeroStat (indexCount i))=
      ∑ x:C,if x.val M.G.p=k then indexCount i x else 0 := by
  rw [M.chart_sum]
  have z:indexCount i (0:C)=0:=by
    unfold indexCount
    rw [show tval ((0:C).val)= -13 from tval_zero _,if_neg (by omega)]
  have row (x:C):indexCount i x=nonzeroStat (indexCount i) x:=by
    unfold nonzeroStat
    split <;> rename_i e
    · rw [e,z]
    · rfl
  have eq (p:F) (y:Word 4) (b:F) (r:Word 2):
    (if (M.chartWord p y b r).val M.G.p=k then indexCount i (M.chartWord p y b r) else 0)=
        if p=k then nonzeroStat (indexCount i) (M.chartWord p y b r) else 0 := by
    rw [M.chart_position ev,row]
  simp only [eq,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  all_goals rfl

private theorem cost_marginal {X:Type*} (A:Finset X) (p:X→Prop) [DecidablePred p]
    (table:X→PairTable) (f:X→ℤ) (i:ℕ)
    (law:∀ x∈A,f x=if p x then
      (if (table x).low=i then (1:ℤ) else 0)+(if (table x).high=i then 1 else 0) else 0) :
    (∑ x∈A,f x)=(marginal (A.filter p) table i:ℤ) := by
  rw [Finset.sum_congr rfl law,←Finset.sum_filter]
  unfold marginal number
  simp only [Finset.card_filter,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_one,Finset.sum_add_distrib]

private theorem index_marginal_partial (cp:c.val M.G.p=0) (k:F) (i:ℕ) :
    let f (x:C):ℤ:=if x.val M.G.p=k then indexCount i x else 0
    (∑ x∈(Binary58.half C j).erase 0,(f x+f (x+c)))=
      (marginal (reprSide k M.G.p j) T.table i:ℤ) := by
  dsimp only
  unfold reprSide
  refine cost_marginal ((Binary58.half C j).erase 0) (fun x:C=>x.val M.G.p=k) T.table _ i ?_
  intro x hx
  have sym:(x+c).val M.G.p=x.val M.G.p:=by
    change x.val M.G.p+c.val M.G.p=x.val M.G.p
    rw [cp,add_zero]
  rw [sym]
  by_cases e:x.val M.G.p=k
  · simp only [e,ite_true]
    exact (point_marginal T x hx i).symm
  · simp only [e,ite_false,add_zero]

private theorem index_marginal_peak (cp:c.val M.G.p=0) (t8:tval c.val=8) (k:F) (i:ℕ) :
    (if c.val M.G.p=k then indexCount i c else 0)=
      if k=0 ∧ i=8 then (1:ℤ) else 0 := by
  unfold indexCount
  rw [cp,t8]
  by_cases h:k=0
  · rw [h]
    by_cases h':i=8
    · rw [h']; rfl
    · have n:(8:ℤ)≠(i:ℤ):=by omega
      simp only [if_neg h',if_neg n,eq_self,true_and,ite_true]
  · have n:(0:F)≠k:=Ne.symm h
    simp only [if_neg n,h,false_and,ite_false]

private theorem pair_sum_without_zero (j:Fin 57) (f:C→ℤ) :
    (∑ x∈(Binary58.half C j).erase 0,f x)+f 0=∑ x∈Binary58.half C j,f x :=
  Finset.sum_erase_add _ _ (by simp [Binary58.half])

set_option maxHeartbeats 480000 in
theorem actual_marginal (ev:∀ x:C,2∣wt x.val)
    (cp:c.val M.G.p=0) (on:c.val j≠0) (t8:tval c.val=8) (k:F) (i:ℕ):
    (marginal (reprSide k M.G.p j) T.table i:ℤ)+(if k=0 ∧ i=8 then 1 else 0)=
      M.sectionSum k (nonzeroStat (indexCount i)) := by
  let f (x:C):ℤ:=if x.val M.G.p=k then indexCount i x else 0
  let pairStat (x:C):ℤ := f x+f (x+c)
  have cut:=pair_sum_without_zero j pairStat
  have sp:(∑ x:C,f x)=∑ x∈Binary58.half C j,pairStat x:=split_sum c j on f
  have h:(∑ x∈(Binary58.half C j).erase 0,pairStat x)=(marginal (reprSide k M.G.p j) T.table i:ℤ):=
    index_marginal_partial M T cp k i
  have zero : f 0=0:=by
    have w:indexCount i (0:C)=0:=by
      unfold indexCount
      rw [show tval ((0:C).val)= -13 from tval_zero _,if_neg (by omega)]
    change (if (0:C).val M.G.p=k then indexCount i (0:C) else 0)=0
    rw [w,ite_self]
  have u:pairStat 0=(if k=0 ∧ i=8 then 1 else 0):=by
    unfold pairStat
    rw [zero,zero_add,zero_add]
    exact index_marginal_peak M cp t8 k i
  exact (congrArg₂ (·+·) h.symm u.symm).trans
    (cut.trans (sp.symm.trans (M.filtered_index_sum ev k i).symm))

theorem actual_marginals (S:OutsideChart M)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (cap:∀ x:C,wt x.val≤42)
    (cp:c.val M.G.p=0) (on:c.val j≠0) (t8:tval c.val=8) :
    insideHist (spectrumList C)[8]! = marginals (reprSide 0 M.G.p j) T.table ∧
      outsideHist (spectrumList C)=marginals (reprSide 1 M.G.p j) T.table := by
  let L:=spectrumList C
  have index (i:Fin 9):L[i.val]! = (spectrumCount C i.val).toNat:=by
    rw [getElem!_pos _ _ (by unfold L spectrumList; simp)]
    exact List.getElem_ofFn _
  have len:L.length=9:=by simp [L,spectrumList]
  have idx (i:Fin 9):((L[i.val]!:ℕ):ℤ)=spectrumCount C i.val:=by
    rw [index,Int.toNat_of_nonneg (sCount_nonneg _)]
  have eH:((L[8]!:ℕ):ℤ)=M.insideFortyTwo:=by
    have a:=M.weight_frequency_split ev 8
    rw [←four_height_count ev cap] at a
    have b: M.sectionSum 1 (nonzeroStat (heightCount 4))=0:=by
      rw [M.section_transport S]
      refine Finset.sum_eq_zero (fun w _=>Finset.sum_eq_zero (fun b _=>Finset.sum_eq_zero (fun r _=>?_)))
      by_cases h:M.chartWord 1 (S.A.eval (NineOneAggregate.bits4 w)) b r=0
      · simp [nonzeroStat,h]
      · unfold nonzeroStat heightCount
        have eq:height (M.chartWord 1 (S.A.eval (NineOneAggregate.bits4 w)) b r).val≠4:=by
          have e:=S.heights w b r
          have t:=S.cap w b r
          change ((S.h w b r).val:ℤ)=height (M.chartWord 1 (S.A.eval (NineOneAggregate.bits4 w)) b r).val at e
          omega
        rw [if_neg h,if_neg eq]
    rw [b,add_zero] at a
    exact (idx 8).trans a.symm
  let E:ℕ:=L[8]!
  have eqE:(E:ℤ)=M.insideFortyTwo:=eH
  have at8:M.sectionSum 0 (nonzeroStat (indexCount 8))=M.insideFortyTwo:=
    M.inside_hist_full S hk hd ev hf hi br hr m six cap (8:Fin 9)
  have n8:0<E:=by
    have x:=actual_marginal M T ev cp on t8 0 8
    rw [at8] at x
    simp only [eq_self,and_self,ite_true] at x
    have z:(0:ℤ)≤(marginal (reprSide 0 M.G.p j) T.table 8:ℤ):=Int.natCast_nonneg _
    omega
  have ecap:E≤4:=by
    have h:M.insideFortyTwo≤4:=(M.inside_quadratic S hk hd ev hf hi br hr m six cap).2.2
    omega
  let Raw:List ℕ:=[52+E,52,4,3,8-2*E,8,0,0,E]
  let U:=reprSide (C:=C) 0 M.G.p j
  let W:=reprSide (C:=C) 1 M.G.p j
  have H (i:Fin 9):M.sectionSum 0 (nonzeroStat (indexCount i.val))=(Raw[i.val]!:ℤ):=by
    rw [M.inside_hist_full S hk hd ev hf hi br hr m six cap i]
    rw [←eqE]
    fin_cases i
    · change 52+(E:ℤ)=((52+E:ℕ):ℤ)
      norm_cast
    · rfl
    · rfl
    · rfl
    · change 8-2*(E:ℤ)=((8-2*E:ℕ):ℤ)
      rw [Nat.cast_sub (by omega : 2*E≤8),Nat.cast_mul]
      rfl
    · rfl
    · rfl
    · rfl
    · rfl
  change insideHist E=marginals U T.table ∧ (L.zipWith (·-·) Raw)=marginals W T.table
  constructor
  · apply List.ext_getElem
    · simp [insideHist,marginals]
    · intro i li ri
      have j9:i<9:=by simpa [marginals] using ri
      let ix:Fin 9:=⟨i,j9⟩
      have x:=actual_marginal M T ev cp on t8 0 i
      have er:M.sectionSum 0 (nonzeroStat (indexCount i))=(Raw[i]!:ℤ):=H ix
      rw [er] at x
      change (↑(marginal U T.table i):ℤ)+(if (0:F)=0 ∧ i=8 then 1 else 0)=(Raw[i]!:ℤ) at x
      simp only [eq_self,true_and] at x
      rw [←getElem!_pos (insideHist E) i li,←getElem!_pos (marginals U T.table) i ri,
        card_marginal U T.table i j9]
      have i46:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8:=by omega
      rcases i46 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [insideHist,Raw,List.getElem!_cons_zero,List.getElem!_cons_succ] at x ⊢ <;>
        norm_num at x <;> push_cast at x <;> omega
  · apply List.ext_getElem
    · rw [List.length_zipWith,len]
      rfl
    · intro i li ri
      have j9:i<9:=by simpa [marginals] using ri
      let ix:Fin 9:=⟨i,j9⟩
      have x:=actual_marginal M T ev cp on t8 1 i
      change (marginal W T.table i:ℤ)+(if (1:F)=0 ∧ i=8 then 1 else 0)=_ at x
      simp only [one_ne_zero,false_and,ite_false,add_zero] at x
      have y:=M.weight_frequency_split ev i
      change M.sectionSum 0 (nonzeroStat (indexCount i))+M.sectionSum 1 (nonzeroStat (indexCount i))=_ at y
      have er:M.sectionSum 0 (nonzeroStat (indexCount i))=(Raw[i]!:ℤ):=H ix
      have ei:(L[i]!:ℤ)=spectrumCount C i:=idx ix
      rw [er,←x,←ei] at y
      rw [←getElem!_pos (marginals W T.table) i ri,card_marginal W T.table i j9,List.getElem_zipWith]
      have f:i<L.length:=by omega
      have l:i<Raw.length:=by simpa [Raw] using j9
      rw [←getElem!_pos L i f,←getElem!_pos Raw i l]
      omega

end Binary57.Chart.OneProjection
