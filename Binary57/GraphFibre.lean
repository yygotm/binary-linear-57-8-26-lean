import Binary57.GraphCount
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
variable {C:BinaryCode 57}
noncomputable def edgeFibre (S:Finset C) (s:C) := S.filter (fun x => x+s∈neighbors S x)

private theorem twice_add (x s:C) : x+s+s=x :=
  Subtype.ext (funext fun i => (by decide : ∀ a b:F,a+b+b=a) _ _)
private theorem flip (x y:C) : x+(x+y)=y := Subtype.ext (funext fun i => (by decide : ∀ a b:F,a+(a+b)=b) _ _)

theorem edge_fibre_sum (S:Finset C) : ∑ s:C,(edgeFibre S s).card=orderedEdges S := by
  change (∑ s:C,(S.filter (fun x => x+s∈neighbors S x)).card)=∑ x∈S,(neighbors S x).card
  have row (s:C) : (S.filter (fun x => x+s∈neighbors S x)).card=∑ x∈S,if x+s∈neighbors S x then 1 else 0 := by simp
  simp_rw [row]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
  have p := Equiv.sum_comp (Equiv.addLeft x) (fun y:C => if y∈neighbors S x then 1 else 0)
  change (∑ s:C,if x+s∈neighbors S x then 1 else 0)=_ at p; simpa using p

theorem fibre_props (ev:∀ x:C,2∣wt x.val) (S:Finset C) (s x:C) (m:x∈edgeFibre S s) :
    x∈S ∧ x+s∈S ∧ s≠0 ∧ dot x.val s.val=0 ∧ x+s∈edgeFibre S s := by
  have b := Finset.mem_filter.mp m
  have n := Finset.mem_filter.mp b.2
  have nz : s≠0 := by rintro rfl; exact n.2.1 (add_zero _)
  have orth := n.2.2
  change dot x.val (x.val+s.val)=0 at orth
  rw [dot_add_right,Symplectic.alternating ev,zero_add] at orth
  refine ⟨b.1,n.1,nz,orth,Finset.mem_filter.mpr ⟨n.1,Finset.mem_filter.mpr ?_⟩⟩
  rw [twice_add]; exact ⟨b.1,n.2.1.symm,(dot_comm _ _).trans n.2.2⟩

theorem fibre_support (ev:∀ x:C,2∣wt x.val) (S:Finset C) (good:∀ x∈S,GoodWord x)
    (l:C →ₗ[F] F) (ones:∀ x∈S,l x=1) (s:C) (nonempty:(edgeFibre S s).Nonempty) :
    s∈Symplectic.supportLayer C 0 ∧ s≠0 ∧ l s=0 := by
  obtain ⟨x,h⟩:=nonempty
  obtain ⟨mx,my,nz,orth,_⟩:=fibre_props ev S s x h
  have o := (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2.2
  have g:=sum_support (good x mx) (good _ my) o
  have q:=halfBit_add ev x (x+s)
  have z:=flip x s
  rw [z] at g q
  rw [(good x mx).1,(good _ my).1,o] at q
  have ll:=ones _ my; rw [map_add,ones x mx] at ll
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,q.trans (by decide)⟩,nz,(by decide : ∀ a:F,1+a=1 → a=0) _ ll⟩

theorem partition_fibre (ev:∀ x:C,2∣wt x.val) (S:Finset C) (s:C) (j:Fin 57) (bit:s.val j=1) :
    (edgeFibre S s).card=2*((edgeFibre S s).filter (fun x=>x.val j=0)).card := by
  let T:=edgeFibre S s
  let left:=T.filter (fun x=>x.val j=0)
  let right:=T.filter (fun x=>¬x.val j=0)
  have bij : left.card=right.card := by
    apply Finset.card_bij' (fun x _ => x+s) (fun x _ => x+s)
    · intro x hx; have b:=Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr; refine ⟨(fibre_props ev S s x b.1).2.2.2.2,?_⟩
      change x.val j+s.val j≠0; rw [b.2,bit,zero_add]; decide
    · intro x hx; have b:=Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr; refine ⟨(fibre_props ev S s x b.1).2.2.2.2,?_⟩
      change x.val j+s.val j=0; rw [(Binary60.Low.bitCases _).resolve_left b.2,bit]; decide
    all_goals intro x _; exact twice_add x s
  have partition:=Finset.card_filter_add_card_filter_not (s:=T) (p:=fun x=>x.val j=0)
  change left.card+right.card=T.card at partition
  change T.card=2*left.card; omega
end Binary57.Marks
