import Binary57.OddThirteenCommon

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def starA : Word 8:=bits8 189
def starB : Word 8:=bits8 198
def starRoot : Word 8:=bits8 24
def starTwo1 : Word 8:=bits8 40
def starTwo2 : Word 8:=bits8 48
def starBoth : Word 8:=bits8 198
def starFours : Finset (Word 8):={starBoth,bits8 75,bits8 149}
def starFrame : Finset (Word 8):=insert starTwo1 (insert starTwo2 starFours)

theorem star_counts :
    shortCounts starA starB 0=0 ∧ longCounts starA starB 0=0 ∧
    pairs (shortCounts starA starB) (longCounts starA starB)=[(1,3),(1,1),(1,1)]:=by decide

theorem star_twos : ∀ x:Word 8,oddSpace starA starB x→wt x=2→
    x=starRoot∨x=starTwo1∨x=starTwo2:=by decide +kernel

private theorem star_bits : ∀ x:Word 8,oddSpace starA starB x→wt x=4→x 5=0→
    (x 1=1∧x 2=1→x=starBoth) ∧
    (x 1=1∧x 2=0→x=bits8 75∨x=bits8 83) :=by decide +kernel

private theorem star_outside_twos {Γ:Finset (Word 8)} (G:ModelInput.FrameProperties Γ)
    (a:starTwo1∈Γ) (b:starTwo2∈Γ):
    ∀ x∈Γ,x≠starTwo1→x≠starTwo2→x 5=0:=by
  intro x xm xa xb
  rcases Binary60.Low.bitCases (x 5) with z|z
  · exact z
  let P:=Γ.filter (fun x=>x 5=1)
  have cap:P.card=2:=frame_bit_count G 5
  have incl:({x,starTwo1,starTwo2}:Finset (Word 8))⊆P:=by
    intro y m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨xm,z⟩
    · exact Finset.mem_filter.mpr ⟨a,by decide⟩
    · exact Finset.mem_filter.mpr ⟨b,by decide⟩
  have lower:=Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro xa xb),
    Finset.card_pair (by decide : starTwo1≠starTwo2),cap] at lower
  omega

private theorem star_frame_fixed (Γ:Finset (Word 8)) (G:ModelInput.FrameProperties Γ)
    (s:starRoot∉Γ) (a:starTwo1∈Γ) (b:starTwo2∈Γ)
    (all:∀ x∈Γ,oddSpace starA starB x ∧ (wt x=2∨wt x=4)):
    ∃ p:Equiv.Perm (Fin 8),Binary57.Cost.permute p firstThree=firstThree ∧
      (∀ x,twoChecks starA starB x↔twoChecks starA starB (Binary57.Cost.permute p x)) ∧
      Binary57.Cost.permute p starRoot=starRoot ∧ Γ.image (Binary57.Cost.permute p)=starFrame:=by
  let A:=Γ.filter (fun x=>x 1=1)
  let B:=Γ.filter (fun x=>x 2=1)
  have a2:A.card=2:=frame_bit_count G 1
  have b2:B.card=2:=frame_bit_count G 2
  have forms (x:Word 8) (mx:x∈Γ) (xa:x≠starTwo1) (xb:x≠starTwo2):
      (x 1=1∧x 2=1→x=starBoth) ∧
      (x 1=1∧x 2=0→x=bits8 75∨x=bits8 83):=by
    obtain ⟨sp,weights⟩:=all x mx
    have w4:=weights.resolve_left (fun w=>
      (star_twos x sp w).elim (fun r=>s (r ▸ mx)) (fun r=>r.elim xa xb))
    exact star_bits x sp w4 (star_outside_twos G a b x mx xa xb)
  have c:starBoth∈Γ:=by
    by_contra h
    have disj:Disjoint A B:=Finset.disjoint_left.mpr (fun x a b=>by
      obtain ⟨m,i⟩:=Finset.mem_filter.mp a
      have j: x 2=1:=(Finset.mem_filter.mp b).2
      have xa:x≠starTwo1:=fun e=>(by decide : starTwo1 1≠1) (e ▸ i)
      have xb:x≠starTwo2:=fun e=>(by decide : starTwo2 1≠1) (e ▸ i)
      exact h (((forms x m xa xb).1 ⟨i,j⟩) ▸ m))
    have d:Disjoint ({starTwo1,starTwo2}:Finset (Word 8)) (A∪B):=by
      rw [Finset.disjoint_left]
      intro x m n
      have r:x=starTwo1∨x=starTwo2:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using m
      rcases r with rfl|rfl <;> rcases Finset.mem_union.mp n with n|n
      · exact (by decide : starTwo1 1≠1) (Finset.mem_filter.mp n).2
      · exact (by decide : starTwo1 2≠1) (Finset.mem_filter.mp n).2
      · exact (by decide : starTwo2 1≠1) (Finset.mem_filter.mp n).2
      · exact (by decide : starTwo2 2≠1) (Finset.mem_filter.mp n).2
    have sub:({starTwo1,starTwo2}:Finset (Word 8))∪(A∪B)⊆Γ:=by
      intro x m
      rcases Finset.mem_union.mp m with m|m
      · have r:x=starTwo1∨x=starTwo2:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using m
        rcases r with rfl|rfl
        · exact a
        · exact b
      · exact (Finset.mem_union.mp m).elim (fun e=>(Finset.mem_filter.mp e).1) (fun e=>(Finset.mem_filter.mp e).1)
    have u:=Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint d,Finset.card_union_of_disjoint disj,a2,b2,
      Finset.card_pair (by decide : starTwo1≠starTwo2),G.size] at u
    omega
  obtain ⟨x,m,n⟩:=Finset.exists_mem_notMem_of_card_lt_card
      (show ({starBoth}:Finset (Word 8)).card<A.card by rw [Finset.card_singleton,a2]; decide)
  obtain ⟨mx,x1⟩:=Finset.mem_filter.mp m
  have xa:x≠starTwo1:=fun e=>(by decide : starTwo1 1≠1) (e ▸ x1)
  have xb:x≠starTwo2:=fun e=>(by decide : starTwo2 1≠1) (e ▸ x1)
  have x2:x 2=0:=(Binary60.Low.bitCases (x 2)).resolve_right
    (fun h=>n (Finset.mem_singleton.mpr ((forms x mx xa xb).1 ⟨x1,h⟩)))
  have f: x=bits8 75∨x=bits8 83:=(forms x mx xa xb).2 ⟨x1,x2⟩
  let P (b:Bool):Equiv.Perm (Fin 8):=if b then Equiv.swap 3 4 else Equiv.refl _
  obtain ⟨r,rv⟩:∃ r:Bool,(Binary57.Cost.permute (P r)) x=bits8 75:=by
    rcases f with h|h
    · exact ⟨false,by rw [h]; decide⟩
    · exact ⟨true,by rw [h]; decide⟩
  let V:=Binary57.Cost.permute (P r)
  have fixed:∀ r:Bool,Binary57.Cost.permute (P r) firstThree=firstThree ∧
    (∀ x,twoChecks starA starB x↔twoChecks starA starB (Binary57.Cost.permute (P r) x)) ∧
    Binary57.Cost.permute (P r) starRoot=starRoot ∧
    ({starTwo1,starTwo2,starBoth}:Finset (Word 8)).image (Binary57.Cost.permute (P r))=
      {starTwo1,starTwo2,starBoth}:=by decide +kernel
  obtain ⟨fp,tp,sp,vp⟩:=fixed r
  let U:Finset (Word 8):=insert (bits8 75) {starTwo1,starTwo2,starBoth}
  have sub:U⊆Γ.image V:=by
    have before:({starTwo1,starTwo2,starBoth}:Finset (Word 8))⊆Γ:=by
      intro y m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
    have im:=Finset.image_subset_image (f:=V) before
    rw [vp] at im
    intro y m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Finset.mem_image.mpr ⟨x,mx,rv⟩
    · exact im m
  refine ⟨P r,fp,tp,sp,?_⟩
  rw [complete_frame _ U (G.permute _) sub (by decide)]
  decide

theorem thirteen_star_frame (Γ:Finset (Word 8)) (G:ModelInput.FrameProperties Γ) (s:Word 8)
    (sp:oddSpace starA starB s) (sw:wt s=2) (ss:s∉Γ)
    (inc:∀ x,oddSpace starA starB x→wt x=2→x≠s→x∈Γ)
    (all:∀ x∈Γ,oddSpace starA starB x ∧ (wt x=2∨wt x=4)) :
    ∃ p:Equiv.Perm (Fin 8),Binary57.Cost.permute p firstThree=firstThree ∧
      (∀ x,twoChecks starA starB x↔twoChecks starA starB (Binary57.Cost.permute p x)) ∧
      Binary57.Cost.permute p s=starRoot ∧ Γ.image (Binary57.Cost.permute p)=starFrame:=by
  let P:Fin 3→Equiv.Perm (Fin 8):=![Equiv.refl _,Equiv.swap 4 5,Equiv.swap 3 5]
  have fix:∀ j:Fin 3,Binary57.Cost.permute (P j) firstThree=firstThree ∧
      (∀ x,twoChecks starA starB x↔twoChecks starA starB (Binary57.Cost.permute (P j) x)) ∧
      (∀ x,oddSpace starA starB x↔oddSpace starA starB (Binary57.Cost.permute (P j) x)):=by decide +kernel
  have e : ∀ x:Word 8,oddSpace starA starB x→wt x=2→
      ∃ j:Fin 3,Binary57.Cost.permute (P j) x=starRoot:=by decide +kernel
  obtain ⟨j,h⟩:=e s sp sw
  let V:=Binary57.Cost.permute (P j)
  have no:starRoot∉Γ.image V:=fun m=>by
    obtain ⟨x,m,q⟩:=Finset.mem_image.mp m
    exact ss (V.injective (q.trans h.symm) ▸ m)
  have tw (x:Word 8) (p:oddSpace starA starB x) (w:wt x=2) (q:x≠starRoot):x∈Γ.image V:=by
    obtain ⟨v,rfl⟩:=V.surjective x
    exact Finset.mem_image.mpr ⟨v,inc v ((fix j).2.2 v |>.mpr p)
      ((permute_weight _ _).symm.trans w) (fun e=>q (e ▸ h)),rfl⟩
  have all' (x:Word 8) (m:x∈Γ.image V):oddSpace starA starB x ∧ (wt x=2∨wt x=4):=by
    obtain ⟨v,vm,rfl⟩:=Finset.mem_image.mp m
    exact ⟨((fix j).2.2 v).mp (all v vm).1,by rw [show wt (V v)=wt v from permute_weight _ _]; exact (all v vm).2⟩
  obtain ⟨p,p0,p1,r,g⟩:=star_frame_fixed _ (G.permute _) no
    (tw starTwo1 (by decide) (by decide) (by decide)) (tw starTwo2 (by decide) (by decide) (by decide)) all'
  refine ⟨p.trans (P j),?_,fun x=>((fix j).2.1 x).trans (p1 (V x)),?_,?_⟩
  · change Binary57.Cost.permute p (V firstThree)=firstThree
    rw [show V firstThree=firstThree from (fix j).1,p0]
  · change Binary57.Cost.permute p (V s)=starRoot
    rw [h,r]
  · rw [Finset.image_image] at g
    exact g

end Binary57.EightOdd
