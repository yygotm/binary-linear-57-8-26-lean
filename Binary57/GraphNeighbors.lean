import Binary57.GoodSet
import Binary57.ThreeWords
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
variable {C:BinaryCode 57}

theorem max_degree (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (S:Finset C) (good:∀ x∈S,GoodWord x) (c:C) (hc:c∈S) : (neighbors S c).card≤6 := by
  by_contra! big
  obtain ⟨f,mem⟩ := card_seven (neighbors S c) (by omega)
  have m i := Finset.mem_filter.mp (mem i)
  obtain ⟨e⟩ : Nonempty (M ≃ₗ[F] C) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hk.symm)
  have q (v:C) (gv:GoodWord v) : halfBit v.val+evalHalf e ev v=0 := by rw [gv.1,good_on_half hk ev hr e v gv]; decide
  apply no_seven_neighbors hk ev hr (evalHalf e ev) c (good_nonzero (good c hc)) (q c (good c hc)) f (fun i=> q _ (good _ (m i).1)) (fun i=>(dot_comm _ _).trans (m i).2.2)
  intro i j ne; apply (Binary60.Low.bitCases _).resolve_left
  intro o; exact triangle_contra hk hd ev hi hr c (f i) (f j) (good _ hc) (good _ (m i).1) (good _ (m j).1)
    (m i).2.1.symm (m j).2.1.symm (fun e=>ne (f.injective e)) (m i).2.2 (m j).2.2 o

 

theorem edge_reps (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (s:C) (j:Fin 57) (bit:s.val j=1) (S:Finset C) (good:∀ x∈S,GoodWord x) (R:Finset C)
    (ok:∀ x∈R,x∈S ∧ x+s∈S ∧ dot x.val s.val=0 ∧ x.val j=0)
    (l:C→ₗ[F] F) (ones:∀ x∈S,l x=1) (ls:l s=0) : R.card≤6 := by
  by_contra! big
  obtain ⟨f,m⟩:=card_seven R (by omega)
  have h i:=ok (f i) (m i)
  have nz : s≠0 := by rintro rfl; exact zero_ne_one bit
  apply no_seven_edges hk ev hr l s nz ls f (fun i => ones _ (h i).1) (fun i=>(h i).2.2.1)
  intro i k ne; apply (Binary60.Low.bitCases _).resolve_left
  intro orth
  let x:=f i; let y:=f k
  change dot x.val y.val=0 at orth
  have p : (x+s).val j=1 := by change (f i).val j+s.val j=1; rw [(h i).2.2.2,bit,zero_add]
  have neq (u:C) (v:u.val j=0) : u≠x+s := fun eq => zero_ne_one (v.symm.trans (eq ▸ p))
  apply triangle_contra hk hd ev hi hr x y (x+s) (good _ (h i).1) (good _ (h k).1) (good _ (h i).2.1)
    (fun eq => ne (f.injective eq)) (neq x (h i).2.2.2) (neq y (h k).2.2.2) orth
  · change dot x.val (x.val+s.val)=0; rw [dot_add_right,Symplectic.alternating ev,(h i).2.2.1,add_zero]
  · change dot y.val (x.val+s.val)=0; rw [dot_add_right,dot_comm y.val x.val,orth,(h k).2.2.1,add_zero]
end Binary57.Marks
