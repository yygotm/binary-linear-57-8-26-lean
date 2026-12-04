import Binary57.FrameCharacter
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

theorem phase_ext {p t : Fin 57} (h : A.profile p=A.profile t) : D.phase p=D.phase t := by
  have e (i : Fin 5) : D.phase p (A.pt i).val=D.phase t (A.pt i).val := congrFun h i
  apply AddMonoidHom.ext; intro z
  rcases A.shape z with ⟨rfl,_⟩|⟨i,rfl,_⟩|⟨i,j,_,rfl,_⟩ <;> simp [e]

theorem degree_total (edge : ∀ p∈D.group 0,∃ i j : Fin 5,i≠j ∧ A.profile p=face i+face j) :
    ∑ i : Fin 5,D.constCount (A.pt i).val=2*(D.group 0).card := by
  have row (p : Fin 57) (hp : p∈D.group 0) : ∑ i : Fin 5,(D.phase p (A.pt i).val).val=2 := by
    obtain ⟨i,j,ne,h⟩ := edge p hp
    change ∑ i,((A.profile p) i).val=2
    rw [← norm_eq_sum,h]; exact (by decide : ∀ i j : Fin 5,i≠j → wt (face i+face j)=2) _ _ ne
  unfold Chart.constCount
  rw [Finset.sum_comm,Finset.sum_congr rfl row]; simp [mul_comm]

theorem phase_edge {p : Fin 57} {i j : Fin 5} (h : A.profile p=face i+face j)
    (z : Word 4) : D.phase p z = D.quotientPair ((A.pt i).val+(A.pt j).val) z := by
  have eq (k : Fin 5) : D.phase p (A.pt k).val = D.quotientPair
      ((A.pt i).val+(A.pt j).val) (A.pt k).val := by
    have h' := congrFun h k
    change D.phase p (A.pt k).val=face i k+face j k at h'
    simpa [map_add,A.B,face,eq_comm] using h'
  rcases A.shape z with ⟨rfl,_⟩|⟨k,rfl,_⟩|⟨k,l,_,rfl,_⟩ <;> simp [eq] <;> abel

theorem both_sites (hi : Function.Injective (column C))
    (edge : ∀ p∈D.group 0,∃ i j : Fin 5,i≠j ∧ A.profile p=face i+face j)
    {p i j} (hp : p∈D.group 0) (ne : i≠j) (h : A.profile p=face i+face j) :
    D.constCount ((A.pt i).val+(A.pt j).val)+2 =
    D.constCount (A.pt i).val+D.constCount (A.pt j).val := by
  have geom : ∀ i j k l : Fin 5,i≠j → k≠l →
      ((face k+face l) i=1 ∧ (face k+face l) j=1 ↔ face k+face l=face i+face j) := by decide +kernel
  have point (x : Fin 57) (hx : x∈D.group 0) : (D.phase x ((A.pt i).val+(A.pt j).val)).val+
      (if x=p then 2 else 0)=(D.phase x (A.pt i).val).val+(D.phase x (A.pt j).val).val := by
    obtain ⟨k,l,kl,xp⟩ := edge x hx
    have eq : ((A.profile x) i=1 ∧ (A.profile x) j=1) ↔ x=p := by
      rw [xp,geom _ _ _ _ ne kl,←h,←xp]
      exact ⟨fun he => D.phase_inj hi 0 hx hp (A.phase_ext he),fun e => congrArg _ e⟩
    rw [map_add,← if_congr eq rfl rfl]
    exact (by decide : ∀ a b : F,(a+b).val+(if a=1 ∧ b=1 then 2 else 0)=a.val+b.val) _ _
  have sum := Finset.sum_congr rfl point
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',hp,ite_true,Chart.constCount] using sum

 

theorem low_edge (hi : Function.Injective (column C)) (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val) (hf : full C) (ell : delta C=96)
    {b : ℕ} (m : (D.group 0).card=2*b+1) (bb : b≤1) :
    ∃ p∈D.group 0,∃ i j : Fin 5,i≠j ∧ A.profile p=face i+face j ∧
      D.constCount ((A.pt i).val+(A.pt j).val)=b ∧
      ∀ k,k≠i → k≠j → D.constCount (A.pt k).val=b := by
  let deg := fun i : Fin 5 => D.constCount (A.pt i).val
  have edge := A.edge_profile hk hd ev hf ell
  have total := A.degree_total edge
  change ∑ i,deg i=_ at total; rw [m] at total
  have low (i : Fin 5) : b≤deg i := by
    have v := D.vertex_lower hk hd ev ell (A.pt i); change _≤1+2*deg i at v; omega
  obtain ⟨i0,extra⟩ : ∃ i,b<deg i := by
    by_contra! all
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => all i)
    simp at sum; omega
  obtain ⟨p,hp,hit⟩ : ∃ p∈D.group 0,A.profile p i0=1 := by
    by_contra! no
    have zero (p) (hp : p∈D.group 0) : (D.phase p (A.pt i0).val).val=0 := by
      have h := no p hp
      exact (by decide : ∀ x : F,x≠1 → x.val=0) _ h
    change b<D.constCount (A.pt i0).val at extra
    unfold Chart.constCount at extra; rw [Finset.sum_eq_zero zero] at extra; omega
  obtain ⟨i,j,ne,profile⟩ := edge p hp
  have incidence : i0=i ∨ i0=j := by
    rw [profile] at hit
    exact (by decide : ∀ i j k : Fin 5,(face i+face j) k=1 → k=i ∨ k=j) _ _ _ hit
  have two (e : Fin 5) (he : e=i ∨ e=j) : 1≤deg e := by
    have bit : (A.profile p e).val=1 := by
      rw [profile]; exact (by decide : ∀ i j e : Fin 5,i≠j → (e=i ∨ e=j) → ((face i+face j) e).val=1) _ _ _ ne he
    rw [←bit]; exact Finset.single_le_sum (s:=D.group 0) (f:=fun t => (D.phase t (A.pt e).val).val) (fun _ _ => Nat.zero_le _) hp
  have di := two i (Or.inl rfl); have dj := two j (Or.inr rfl)
  have surplus : b+2≤deg i+deg j := by rcases incidence with rfl|rfl <;> omega
  let rest := (Finset.univ.erase i).erase j
  have card : rest.card=3 := by simp [rest,Finset.card_erase_of_mem,Ne.symm ne]
  have left := Finset.add_sum_erase (Finset.univ.erase i) deg (a:=j) (by simp [Ne.symm ne])
  have right := Finset.add_sum_erase Finset.univ deg (a:=i) (by simp)
  change deg j+∑ x∈rest,deg x=_ at left
  have mass := Finset.sum_le_sum (s:=rest) (fun x _ => low x)
  simp only [Finset.sum_const,card,nsmul_eq_mul] at mass
  have endSum : deg i+deg j=b+2 := by omega
  have restSum : (∑ x∈rest,deg x)=∑ _∈rest,b := by simp only [Finset.sum_const,card,nsmul_eq_mul]; omega
  have all := (Finset.sum_eq_sum_iff_of_le (s:=rest) (f:=fun _ => b) (g:=deg) (fun x _ => low x)).mp restSum.symm
  have e := A.both_sites hi edge hp ne profile
  change _+2=deg i+deg j at e
  exact ⟨p,hp,i,j,ne,profile,by omega, fun k ki kj => (all k (by simp [rest,ki,kj])).symm⟩

end Binary57.FiveFrame
