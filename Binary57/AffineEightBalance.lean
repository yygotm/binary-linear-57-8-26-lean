import Binary57.NineOutsideSupport
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem affine_eight_balance (A:Finset (Word 6)) (r:Word 6) (eight:A.card=8)
    (closed:∀ x∈A,x+r∈A) (swap:∀ x∈A,D.qBase (x+r)=D.qBase x+1) :
    (A.filter (fun x=>D.qBase x=1)).card=4 ∧ (∑ x∈A,x)=0 := by
  let Z:=A.filter (fun x=>D.qBase x=0)
  let O:=A.filter (fun x=>D.qBase x=1)
  let t:=Equiv.addRight r
  have twice (x:Word 6):x+r+r=x:=by
    rw [add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,add_zero]
  have im:Z.image t=O:=by
    apply Finset.Subset.antisymm
    · intro x hx; obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨ma,q⟩:=Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨closed y ma,by change D.qBase (y+r)=1; rw [swap y ma,q,zero_add]⟩
    · intro x hx
      obtain ⟨ma,q⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨x+r,Finset.mem_filter.mpr ⟨closed x ma,by rw [swap x ma,q]; decide⟩,twice x⟩
  have eq:Z.card=O.card:=by rw [←im,Finset.card_image_of_injective _ t.injective]
  have parts:Z.card+O.card=A.card:=by
    rw [show O=A.filter (fun x=>¬D.qBase x=0) from by
      ext x
      simp only [O,Finset.mem_filter]
      exact and_congr_right (fun _=>(by decide : ∀ a:F,a=1 ↔ ¬a=0) _)]
    exact Finset.card_filter_add_card_filter_not _
  have four:Z.card=4:=by omega
  refine ⟨by change O.card=4; omega,?_⟩
  have zid:Z∪O=A := by
    ext x; simp only [Z,O,Finset.mem_union,Finset.mem_filter]
    rcases Binary60.Low.bitCases (D.qBase x) with p|p <;> simp [p]
  have dis:Disjoint Z O := Finset.disjoint_left.mpr (fun x mx my=>
    zero_ne_one ((Finset.mem_filter.mp mx).2.symm.trans (Finset.mem_filter.mp my).2))
  rw [←zid,Finset.sum_union dis,←im,Finset.sum_image t.injective.injOn]
  change (∑ x∈Z,x)+∑ x∈Z,(x+r)=0
  rw [Finset.sum_add_distrib,Finset.sum_const,four]
  have z4:4 • r=0:=by funext i; exact (by decide : ∀ x:F,4 • x=0) (r i)
  rw [z4,add_zero]
  exact (add_eq_zero_iff_eq _ _).mpr rfl
end Binary57.Chart
