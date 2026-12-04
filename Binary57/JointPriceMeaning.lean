import Binary57.JointPriceCheck
namespace Binary57.LocalPrices.JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem sum_list_index {X : Type*} (L:List X) (f:X→ℤ) :
    (∑ i:Fin L.length,f L[i])=(L.map f).sum := by
  rw [←List.sum_ofFn]
  congr 1
  rw [List.ofFn_eq_map]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

 

theorem impossible (M:Model) (C:Certificate) (ok:check M C=true)
    (J:Group→Point→ℕ) (actual:Point→Quad)
    (validHalf:∀ g x,(M.scalar g x).admits (J g x))
    (localShape:∀ x,actual x∈cuts ∧ admitsQuad M x (actual x)=true)
    (ranks:∀ x, ∃ e:Group≃Group,∀ g,
      min (J g x) ((M.scalar g x).height-J g x)=(actual x).groupMin (e g))
    (cube:(∑ x:Point,score M x (actual x))≤M.bound)
    (walsh:∀ p∈C.terms,
      let u:=p.origin M+∑ x:Point,p.eval M x ((M.scalar p.group x).signal (J p.group x))
      0≤u ∧ u≤p.cap M)
    (budget:(∑ g:Group,∑ x:Point,(M.scalar g x).cost (J g x))≤M.budget) :
    False := by
  classical
  obtain ⟨⟨den,charge⟩,ceil,floor,tooLarge⟩:=accepted_rows M C ok
  let get (i:Fin C.terms.length):Freq:=C.terms[i]
  let cost (g:Group) (x:Point):ℤ:=(M.scalar g x).cost (J g x)
  let hist (g:Group) (x:Point):ℤ:=C.histogram x (min (J g x) ((M.scalar g x).height-J g x))
  let term (i:Fin C.terms.length) (x:Point):ℤ:=
    (get i).eval M x ((M.scalar (get i).group x).signal (J (get i).group x))
  have L (g:Group) (x:Point) : C.floor g x≤C.den*cost g x+hist g x+
      ∑ i:Fin C.terms.length,if (get i).group=g then (get i).slope*term i x else 0 := by
    have e:=floor g x (J g x) (validHalf g x)
    dsimp only [floorAt] at e
    rw [←sum_list_index C.terms] at e
    simp only [cost,hist,term,get]
    convert e using 2
    apply Finset.sum_congr rfl
    intro i _
    split
    · rename_i h
      rw [h]
    · rfl
  have H (x:Point) :
      (∑ g:Group,hist g x)-C.charge*score M x (actual x)≤C.ceiling x := by
    obtain ⟨e,h⟩:=ranks x
    have eq:(∑ g:Group,hist g x)=histCost C x (actual x):=by
      rw [histCost,List.sum_ofFn]
      exact Fintype.sum_equiv e _ _ (fun g=>by simp only [hist,h])
    rw [eq]
    exact ceil x _ (localShape x).1 (localShape x).2
  have R (i:Fin C.terms.length) :
      0≤(get i).origin M+∑ x:Point,term i x ∧
      (get i).origin M+∑ x:Point,term i x≤(get i).cap M:=
    walsh _ (List.getElem_mem _)
  have LC (g:Group) (x:Point) : C.floor g x≤C.den*cost g x+hist g x+
      ∑ i:Fin C.terms.length,@ite ℤ ((get i).group=g) (Classical.propDecidable _)
        ((get i).slope*term i x) 0 := by
    have e:=L g x
    convert e using 2
    apply Finset.sum_congr rfl
    intro i _
    by_cases h:(get i).group=g <;> simp [h]
  have A:=joint_lower C.den C.charge M.bound charge
    (fun i=>(get i).group) (fun i=>(get i).slope) (fun i=>(get i).origin M)
    (fun i=>(get i).cap M) cost C.floor hist C.ceiling (fun x=>score M x (actual x))
    term LC H cube R
  rw [sum_list_index C.terms (fun p=>p.origin M*p.slope-p.cap M*max p.slope 0)] at A
  have G:total M C≤C.den*(∑ g:Group,∑ x:Point,cost g x):=by
    simp only [total,List.sum_ofFn]
    exact A
  have B:C.den*(∑ g:Group,∑ x:Point,cost g x)≤C.den*M.budget:=
    mul_le_mul_of_nonneg_left budget den.le
  exact (not_lt_of_ge (G.trans B)) tooLarge

end Binary57.LocalPrices.JointCheck
