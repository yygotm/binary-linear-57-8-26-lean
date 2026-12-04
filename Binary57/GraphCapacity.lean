import Binary57.GraphFibre
import Binary57.GraphNeighbors
import Binary57.HeightLayers
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C:BinaryCode 57}

private theorem fibre_twelve (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (S:Finset C) (good:∀ x∈S,GoodWord x) (l:C →ₗ[F] F) (ones:∀ x∈S,l x=1)
    (s:C) (ns:s≠0) (ls:l s=0) : (edgeFibre S s).card≤12 := by
  obtain ⟨j,nj⟩:=active_bit ns
  have bit : s.val j=1 := (Binary60.Low.bitCases _).resolve_left nj
  let R:=(edgeFibre S s).filter (fun x:C => x.val j=0)
  have ok (x:C) (hx:x∈R) : x∈S ∧ x+s∈S ∧ dot x.val s.val=0 ∧ x.val j=0 := by
    have a : x∈edgeFibre S s ∧ x.val j=0 := Finset.mem_filter.mp hx
    have b:=fibre_props ev S s x a.1
    exact ⟨b.1,b.2.1,b.2.2.2.1,a.2⟩
  have h:=edge_reps hk hd ev hi hr s j bit S good R ok l ones ls
  have v:(edgeFibre S s).card=2*R.card:=partition_fibre ev S s j bit
  omega

private theorem support_zero : (0:C)∈supportLayer C 0 := by
  simp only [supportLayer,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · norm_num [heightParity,height,halfBit]; decide
  · simp [halfBit]

private theorem counting {X:Type*} [Fintype X] [DecidableEq X] (E:Finset X) (z y:X)
    (mz:z∈E) (my:y∈E) (ne:y≠z) (f:X→ℕ) (ok:∀ x,0<f x → x∈E ∧ x≠z ∧ x≠y ∧ f x≤12) :
    (∑ x,f x)+24≤E.card*12 := by
  let T := (E.erase z).erase y
  have yz : y∈E.erase z := Finset.mem_erase.mpr ⟨ne,my⟩
  have c0 := Finset.card_erase_add_one mz
  have c1 : T.card+1=(E.erase z).card := Finset.card_erase_add_one yz
  have small (x:X) : f x ≤ (if x∈T then 12 else 0) := by
    by_cases pos:0<f x
    · obtain ⟨m,a,b,k⟩:=ok x pos
      rw [if_pos (show x∈T from Finset.mem_erase.mpr ⟨b,Finset.mem_erase.mpr ⟨a,m⟩⟩)]; exact k
    · have z:f x=0 := by omega
      rw [z]; exact Nat.zero_le _
  have t:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>small x)
  have v:(∑ x:X,if x∈T then 12 else 0)=T.card*12 := by simp [Finset.sum_ite_mem]
  rw [v] at t; omega

private theorem with_half (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (S:Finset C) (good:∀ x∈S,GoodWord x) (l:C →ₗ[F] F) (nz:l≠0) (ones:∀ x∈S,l x=1) :
    (orderedEdges S:ℤ)≤12*(singularTotal C-1) := by
  obtain ⟨y,m,ly⟩:=singular_spans hk ev hr l nz
  have y0 : y≠0 := by rintro rfl; exact ly (map_zero l)
  have ok (x:C) (pos:0<(edgeFibre S x).card) : x∈supportLayer C 0 ∧ x≠0 ∧ x≠y ∧ (edgeFibre S x).card≤12 := by
    obtain ⟨ms,ns,ls⟩:=fibre_support ev S good l ones x (Finset.card_pos.mp pos)
    exact ⟨ms,ns,fun e=>ly ((congrArg l e).symm.trans ls),fibre_twelve hk hd ev hi hr S good l ones x ns ls⟩
  have n:=counting (supportLayer C 0) (0:C) y support_zero m y0 (fun x=> (edgeFibre S x).card) ok
  rw [edge_fibre_sum] at n
  have bound:=singular_lower hd ev
  omega

 

theorem edge_capacity (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (S:Finset C) (good:∀ x∈S,GoodWord x) (nonempty:S.Nonempty) :
    (orderedEdges S:ℤ)≤12*(singularTotal C-1) := by
  obtain ⟨e⟩ : Nonempty (M ≃ₗ[F] C) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hk.symm)
  have one (x:C) (m:x∈S) := good_on_half hk ev hr e x (good x m)
  apply with_half hk hd ev hi hr S good (evalHalf e ev) ?_ one
  obtain ⟨x,m⟩:=nonempty; intro z; have o:=one x m; rw [z] at o; exact zero_ne_one o
end Binary57.Marks
