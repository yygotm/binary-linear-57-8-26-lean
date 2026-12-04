import Binary57.NineZeroLabelGeometry
import Binary57.ResidualMatch
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic EightOdd
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

def partitions : List (Fin 4→ℕ) :=
  (List.range 10).flatMap fun a=>
    (List.range (10-a)).flatMap fun b=>
      (List.range (10-a-b)).map fun c=>![a,b,c,9-a-b-c]

def countShape (i:Fin 4) (j:Fin 4):ℕ :=
  if i=0 then ![0,3,3,3] j
  else if i=1 then ![1,2,3,3] j
  else if i=2 then ![1,2,2,4] j
  else ![2,2,2,3] j

def shapeLabels (i:Fin 4) (j:Fin 9):Fin 4 :=
  if j.val<countShape i 0 then 0
  else if j.val<countShape i 0+countShape i 1 then 1
  else if j.val<countShape i 0+countShape i 1+countShape i 2 then 2
  else 3

theorem integer_shapes :
    ∀ p∈partitions, (∀ i j:Fin 4,i≠j→3≤p i+p j)→
      ∃ (k:Fin 4) (e:Fin 4≃Fin 4),∀ i,p i=countShape k (e i) := by decide +kernel

theorem partition_contains (p:Fin 4→ℕ) (h:(∑ i,p i)=9) : p∈partitions := by
  rw [Fin.sum_univ_four] at h
  refine List.mem_flatMap.mpr ⟨p 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨p 1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨p 2,List.mem_range.mpr (by omega),?_⟩
  have e:p 3=9-p 0-p 1-p 2:=by omega
  funext i
  fin_cases i <;> first | rfl | exact e.symm

theorem shape_counts (i j:Fin 4) :
    (Finset.univ.filter (fun a:Fin 9=>shapeLabels i a=j)).card=countShape i j :=
  (by decide : ∀ i j:Fin 4,
    (Finset.univ.filter (fun a:Fin 9=>shapeLabels i a=j)).card=countShape i j) i j

 

theorem normalized_nine_labels {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=9)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (zero:D.markSum=0) :
    ∃ (k:Fin 4) (e:Fin 9≃Fin 9),∀ x:Word 9,
      x∈(D.siteEval m).range ↔
        ∀ i j:Fin 4,(∑ a:Fin 9,if shapeLabels k a=i then x (e.symm a) else 0)=
                     ∑ a:Fin 9,if shapeLabels k a=j then x (e.symm a) else 0 := by
  obtain ⟨P,l,sur,ker,_,law⟩:=labels_for_nine D m hk hd ev br hr zero
  let L (i:Fin 9):Fin 4:=labelOf (l i)
  let n (i:Fin 4):ℕ:=(Finset.univ.filter (fun j:Fin 9=>L j=i)).card
  have total:(∑ i,n i)=9:=by
    have h:=Finset.card_eq_sum_card_fiberwise
      (s:=Finset.univ) (t:=Finset.univ) (f:=L) (fun _ _=>Finset.mem_univ _)
    exact h.symm.trans (by decide)
  have min3 (i j:Fin 4) (ij:i≠j):3≤n i+n j:=two_label_min D m hr hf hi P l sur ker law i j ij
  obtain ⟨k,p,shape⟩:=integer_shapes n (partition_contains n total) min3
  have same (j:Fin 4):(Finset.univ.filter (fun a:Fin 9=>p (L a)=j)).card=
      (Finset.univ.filter (fun a:Fin 9=>shapeLabels k a=j)).card:=by
    rw [shape_counts]
    have t:(Finset.univ.filter (fun a:Fin 9=>p (L a)=j))=
        Finset.univ.filter (fun a:Fin 9=>L a=p.symm j):=by ext a; simp [Equiv.eq_symm_apply]
    rw [t]
    change n (p.symm j)=_
    rw [shape,p.apply_symm_apply]
  obtain ⟨e,eLaw⟩:=Cost.match_labels (fun a=>p (L a)) (shapeLabels k) same
  refine ⟨k,e,fun x=>?_⟩
  rw [←ker,LinearMap.mem_ker,law,Prod.mk_eq_zero,block_parities]
  have X (i:Fin 4): (∑ a:Fin 9,if shapeLabels k a=i then x (e.symm a) else 0)=
      parityAt l x (p.symm i) := by
    rw [←Equiv.sum_comp e (fun a=>if shapeLabels k a=i then x (e.symm a) else 0)]
    unfold parityAt
    apply Finset.sum_congr rfl
    intro a _
    simp only [e.symm_apply_apply,eLaw]
    change (if p (L a)=i then x a else 0)=if L a=p.symm i then x a else 0
    simp only [Equiv.eq_symm_apply]
  simp only [X]
  exact ⟨fun h i j=>h (p.symm i) (p.symm j),fun h i j=>by simpa only [p.symm_apply_apply] using h (p i) (p j)⟩

end Binary57.NineZero
