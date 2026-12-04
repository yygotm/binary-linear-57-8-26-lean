import Binary57.ThreeWords
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57}

def MonoSet (S:Finset C) (u:F) (n:ℕ):Prop:=
  ∃ T:Finset C,T⊆S ∧ n≤T.card ∧ ∀ x∈T,∀ y∈T,x≠y → dot x.val y.val=u

private theorem mono_subset {S U:Finset C} {u n} (sub:S⊆U) (h:MonoSet S u n):MonoSet U u n:=by
  obtain ⟨T,t,k,p⟩:=h; exact ⟨T,t.trans sub,k,p⟩

private theorem mono_pair (S:Finset C) (x y:C) (mx:x∈S) (my:y∈S) (ne:x≠y) (u:F)
    (e:dot x.val y.val=u):MonoSet S u 2:=by
  refine ⟨{x,y},Finset.insert_subset mx (Finset.singleton_subset_iff.mpr my),by simp [ne],?_⟩
  intro a ha b hb neq
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb; rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (neq rfl).elim
  · exact e
  · exact (dot_comm _ _).trans e
  · exact (neq rfl).elim

private theorem easy (S:Finset C) (n:ℕ) (u v:F) (bits:∀ t:F,t=u ∨ t=v) (sz:n≤S.card):
    MonoSet S u 2 ∨ MonoSet S v n:=by
  by_cases p:MonoSet S u 2
  · exact Or.inl p
  · exact Or.inr ⟨S,Finset.Subset.rfl,sz,fun x mx y my ne=>(bits _).resolve_left (fun e=>p (mono_pair S x y mx my ne u e))⟩

private theorem bigger {S T:Finset C} {u n} {x:C} (mx:x∈S)
    (side:∀ y∈T,y∈S ∧ y≠x ∧ dot x.val y.val=u) (H:MonoSet T u n): MonoSet S u (n+1):=by
  obtain ⟨V,sub,k,p⟩:=H
  have out:x∉V:=fun h=>(side x (sub h)).2.1 rfl
  refine ⟨insert x V,Finset.insert_subset mx (fun y h=>(side y (sub h)).1),by rw [Finset.card_insert_of_notMem out]; omega,?_⟩
  intro a ha b hb ab; rcases Finset.mem_insert.mp ha with rfl|aa <;> rcases Finset.mem_insert.mp hb with rfl|bb
  · exact (ab rfl).elim
  · exact (side b (sub bb)).2.2
  · exact (dot_comm _ _).trans (side a (sub aa)).2.2
  · exact p _ aa _ bb ab

private theorem step (a b n m:ℕ) (hn:0<n)
    (left:∀ S:Finset C,n≤S.card → MonoSet S 0 a ∨ MonoSet S 1 (b+1))
    (right:∀ S:Finset C,m≤S.card → MonoSet S 0 (a+1) ∨ MonoSet S 1 b)
    (S:Finset C) (k:n+m≤S.card):MonoSet S 0 (a+1) ∨ MonoSet S 1 (b+1):=by
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0<S.card by omega)
  let U:=S.erase x
  let A:=U.filter (fun y=>dot x.val y.val=0)
  let B:=U.filter (fun y=>¬dot x.val y.val=0)
  have sa (y:C) (h:y∈A):y∈S ∧ y≠x ∧ dot x.val y.val=0:=by
    obtain ⟨h,p⟩:=Finset.mem_filter.mp h; exact ⟨(Finset.mem_erase.mp h).2,(Finset.mem_erase.mp h).1,p⟩
  have sb (y:C) (h:y∈B):y∈S ∧ y≠x ∧ dot x.val y.val=1:=by
    obtain ⟨h,p⟩:=Finset.mem_filter.mp h; exact ⟨(Finset.mem_erase.mp h).2,(Finset.mem_erase.mp h).1,(Binary60.Low.bitCases _).resolve_left p⟩
  have size:A.card+B.card=S.card-1:=by rw [←Finset.card_erase_of_mem hx]; exact Finset.card_filter_add_card_filter_not (fun y:C=>dot x.val y.val=0)
  by_cases big:n≤A.card
  · rcases left A big with h|h
    · exact Or.inl (bigger hx sa h)
    · exact Or.inr (mono_subset (fun y hy=>(sa y hy).1) h)
  · rcases right B (by omega) with h|h
    · exact Or.inl (mono_subset (fun y hy=>(sb y hy).1) h)
    · exact Or.inr (bigger hx sb h)

private theorem six (S:Finset C) (sz:6≤S.card):MonoSet S 0 3 ∨ MonoSet S 1 3:=
  step 2 2 3 3 (by decide) (fun T h=>easy T 3 0 1 Binary60.Low.bitCases h)
    (fun T h=>(easy T 3 1 0 (fun v=>(Binary60.Low.bitCases v).symm) h).symm) S sz

theorem four_good (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (S:Finset C) (ok:∀ x∈S,GoodWord x) (sz:10≤S.card):MonoSet S 1 4:=by
  rcases step 2 3 4 6 (by decide) (fun T h=>easy T 4 0 1 Binary60.Low.bitCases h) six S sz with p|p
  · obtain ⟨T,t,n,h⟩:=p
    have card:Fintype.card (Fin 3)≤Fintype.card T:=by simpa using n
    let f:Fin 3 ↪ T := (Fin.castLEEmb (show 3≤Fintype.card T by simpa using card)).trans (Fintype.equivFin T).symm.toEmbedding
    let x (i:Fin 3):C:=(f i).val
    have inj:Function.Injective x:=fun _ _ e=>f.injective (Subtype.ext e)
    have good (i:Fin 3):GoodWord (x i):=ok _ (t (f i).property)
    have edge (i j:Fin 3) (ij:i≠j):dot (x i).val (x j).val=0:=h _ (f i).property _ (f j).property (fun e=>ij (inj e))
    exact (triangle_contra hk hd ev hi hr _ _ _ (good 0) (good 1) (good 2)
      (fun e=>absurd (inj e) (by decide : (0:Fin 3)≠1)) (fun e=>absurd (inj e) (by decide : (0:Fin 3)≠2))
      (fun e=>absurd (inj e) (by decide : (1:Fin 3)≠2)) (edge 0 1 (by decide)) (edge 0 2 (by decide)) (edge 1 2 (by decide))).elim
  · exact p
theorem six_mono (S:Finset C) (sz:6≤S.card):MonoSet S 0 3 ∨ MonoSet S 1 3:=six S sz
theorem add_one_nonorth {S T:Finset C} {x:C} (m:x∈S)
    (side:∀ y∈T,y∈S ∧ y≠x ∧ dot x.val y.val=1) (p:MonoSet T 1 3):MonoSet S 1 4:=bigger m side p
end Binary57.Marks
