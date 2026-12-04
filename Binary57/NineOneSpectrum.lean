import Binary57.NineOneInsideStats
import Binary57.NineOneActualTotals
import Binary57.NineOneProfilesComplete
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary57.NineOneAggregate
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

def indexCount (j:ℕ) (x:C):ℤ:=if tval x.val=j then 1 else 0
noncomputable def spectrumCount (C:BinaryCode 57) (j:ℕ):ℤ:=
  ∑ x∈Finset.univ.erase (0:C),indexCount j x

noncomputable def spectrumList (C:BinaryCode 57):List ℕ:=
  List.ofFn (fun i:Fin 9=>(spectrumCount C i.val).toNat)

theorem sCount_nonneg (j:ℕ):0≤spectrumCount C j:=
  Finset.sum_nonneg (fun _ _=>by unfold indexCount; split <;> omega)

theorem t_index (hd:HasMinDistanceAtLeast C 26) (cap:∀ x:C,wt x.val≤42) (x:C) (nz:x≠0):
    0≤tval x.val ∧ tval x.val≤8 := by
  have h:=hd x.val x.property (fun eq=>nz (Subtype.ext eq))
  have b:=cap x
  unfold tval
  change 26≤hammingNorm x.val at h
  change hammingNorm x.val≤42 at b
  omega

theorem weighted_spectrum (hd:HasMinDistanceAtLeast C 26) (cap:∀ x:C,wt x.val≤42) (g:ℤ→ℤ):
    (∑ j:Fin 9,spectrumCount C j.val*g j.val)=
      ∑ x∈Finset.univ.erase (0:C),g (tval x.val) := by
  simp only [spectrumCount,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have t:=t_index hd cap x (Finset.mem_erase.mp hx).1
  let j:Fin 9:=⟨(tval x.val).toNat,by omega⟩
  have eq:(j.val:ℤ)=tval x.val:=Int.toNat_of_nonneg t.1
  have E (i:Fin 9):indexCount i.val x*g i.val=if i=j then g j.val else 0:=by
    unfold indexCount
    rw [←eq]
    by_cases h:i=j
    · subst i; simp
    · have d:(j.val:ℤ)≠i.val:=fun z=>h (Fin.ext (by exact_mod_cast z.symm))
      simp only [h,d,ite_false,zero_mul]
  simp only [E,Finset.sum_ite_eq',Finset.mem_univ,ite_true,eq]

theorem weight_frequency_split (ev:∀ x:C,2∣wt x.val) (j:ℕ) :
    M.sectionSum 0 (nonzeroStat (indexCount j))+
      M.sectionSum 1 (nonzeroStat (indexCount j))=spectrumCount C j :=
  M.section_zero_sum _

theorem outside_count_map (S:OutsideChart M) (hk:rank C=8)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (f:C→ℤ) (g:ℕ→ℕ→ℤ)
    (h:∀ x:C,x≠0→f x=g (halfBit x.val).val (height x.val).toNat) :
    M.sectionSum 1 (nonzeroStat f)=∑ w:Fin 16,∑ b:F,∑ r:Word 2,g (NineOneAggregate.q w.val) (S.h w b r).val := by
  rw [M.section_transport S]
  refine Finset.sum_congr rfl (fun w _=>Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun r _=>?_)))
  let x:=M.chartWord 1 (S.A.eval (bits4 w)) b r
  have nx:x≠0:=M.chartWord_ne _ _ _ _ (Or.inl one_ne_zero)
  change nonzeroStat f x=_
  rw [nonzeroStat,if_neg nx,h x nx]
  have eq:halfBit x.val=D.qBase (M.e (bits2 b 1,S.A.eval (bits4 w))):=
    D.q_descends hk ev (by omega) _ r
  rw [eq,S.form,bit_q,numeric_q,NineOneAggregate.q,show height x.val=((S.h w b r).val:ℤ) from (S.heights w b r).symm]
  rfl

theorem outside_nonzero_stat (S:OutsideChart M) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) :
    let x:=S.outsideTotals
    M.sectionSum 1 (nonzeroStat (bitStat 0 oddHeight))=x.singOdd ∧
    M.sectionSum 1 (nonzeroStat (bitStat 1 oddHeight))=x.otherOdd ∧
    M.sectionSum 1 (nonzeroStat (bitStat 0 (heightCount 3)))=x.singThree ∧
    M.sectionSum 1 (nonzeroStat (bitStat 1 (heightCount 3)))=x.otherThree ∧
    M.sectionSum 1 (nonzeroStat (heightCount 4))=x.fours ∧
    M.sectionSum 1 (nonzeroStat (fun a:C=>(height a.val)^2))=x.square := by
  dsimp only
  obtain ⟨o0,o1,n1,n0,fr,sq,_⟩:=S.outside_expansion
  have hn (w:Fin 16):NineOneAggregate.q w.val=0 ∨ NineOneAggregate.q w.val=1:=by
    unfold NineOneAggregate.q; omega
  have nn (x:C) (nx:x≠0):0≤height x.val := height_nonneg_word hd ev x nx
  have oddstat (k:F):
      M.sectionSum 1 (nonzeroStat (bitStat k oddHeight))=
        ∑ w:Fin 16,if NineOneAggregate.q w.val=k.val then (oddTotal (S.h w):ℤ) else 0 := by
    rw [M.outside_count_map S hk ev br _ (fun q n=>if q=k.val then (n%2:ℕ) else (0:ℤ)) (fun a na=>?_)]
    · apply Finset.sum_congr rfl
      intro w _
      by_cases H:NineOneAggregate.q w.val=k.val
      · simp only [H,eq_self,ite_true,←Nat.cast_sum,oddTotal]
      · simp only [H,ite_false,Finset.sum_const_zero]
    · unfold bitStat oddHeight
      have h:halfBit a.val=k ↔ (halfBit a.val).val=k.val:=(ZMod.val_injective 2).eq_iff.symm
      by_cases L:halfBit a.val=k
      · simp only [L,h.mp L,ite_true,Int.natCast_mod,Int.toNat_of_nonneg (nn a na),Nat.cast_ofNat]
      · simp only [L,show (halfBit a.val).val≠k.val from fun e=>L (h.mpr e),ite_false]
  have highstat (k:F) (i:ℕ):
      M.sectionSum 1 (nonzeroStat (bitStat k (heightCount i)))=
        ∑ w:Fin 16,if NineOneAggregate.q w.val=k.val then (numHeight (S.h w) i:ℤ) else 0 := by
    rw [M.outside_count_map S hk ev br _ (fun q n=>if q=k.val ∧ n=i then 1 else 0) (fun a na=>?_)]
    · apply Finset.sum_congr rfl
      intro w _
      by_cases H:NineOneAggregate.q w.val=k.val
      · simp only [H,eq_self,true_and,ite_true,numHeight,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      · simp only [H,false_and,ite_false,Finset.sum_const_zero]
    · unfold bitStat heightCount
      have h:halfBit a.val=k ↔ (halfBit a.val).val=k.val:=(ZMod.val_injective 2).eq_iff.symm
      have p:=nn a na
      have ty:(height a.val).toNat=i ↔ height a.val=i:=by omega
      by_cases L:halfBit a.val=k
      · simp only [L,h.mp L,ite_true,true_and,ty]
      · simp only [L,show (halfBit a.val).val≠k.val from fun e=>L (h.mpr e),false_and,ite_false]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [oddstat,o0,Nat.cast_sum,ZMod.val_zero]
    apply Finset.sum_congr rfl
    intro w _
    rcases hn w with h|h <;> simp [h]
  · rw [oddstat,o1,Nat.cast_sum,ZMod.val_one]
    apply Finset.sum_congr rfl
    intro w _
    rcases hn w with h|h <;> simp [h]
  · change M.sectionSum 1 (nonzeroStat (bitStat 0 (heightCount ((3:ℕ):ℤ))))=_
    rw [highstat 0 3,n0,Nat.cast_sum,ZMod.val_zero]
    apply Finset.sum_congr rfl
    intro w _
    rcases hn w with h|h <;> simp [h]
  · change M.sectionSum 1 (nonzeroStat (bitStat 1 (heightCount ((3:ℕ):ℤ))))=_
    rw [highstat 1 3,n1,Nat.cast_sum,ZMod.val_one]
    apply Finset.sum_congr rfl
    intro w _
    rcases hn w with h|h <;> simp [h]
  · rw [outside_count_map M S hk ev br _ (fun _ n=>if n=4 then 1 else 0),fr]
    · simp only [numHeight,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    · intro a na
      unfold heightCount
      have p:=nn a na
      have ty:(height a.val).toNat=4 ↔ height a.val=4:=by omega
      simp only [ty]
  · rw [outside_count_map M S hk ev br _ (fun _ n=>(n:ℤ)^2),sq]
    · simp only [sumSquare,Nat.cast_sum,Nat.cast_mul,pow_two]
    · intro a na
      rw [Int.toNat_of_nonneg (nn a na)]

end Binary57.Chart.OneProjection
