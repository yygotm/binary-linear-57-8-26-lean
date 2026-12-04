import Binary57.Residual48
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192

theorem block_total {I : Type*} [Fintype I] (h : I → Word 2) (nz : ∀ i,h i≠0) :
    mult h (unpack 1)+mult h (unpack 2)+mult h (unpack 3)=Fintype.card I := by
  classical
  simp only [mult,Finset.card_filter,←Finset.sum_add_distrib]
  have term (i : I) : (if h i=unpack 1 then 1 else 0)+(if h i=unpack 2 then 1 else 0)+
      (if h i=unpack 3 then 1 else 0)=(1:Nat) :=
    (by decide : ∀ x : Word 2,x≠0 → (if x=unpack 1 then 1 else 0)+(if x=unpack 2 then 1 else 0)+
      (if x=unpack 3 then 1 else 0)=(1:Nat)) _ (nz i)
  simp [term]

theorem fixed_count_0 : ∀ t : Word 2,fixedCount2 0 t=(Finset.univ.filter (fun p => (show Word 2 from label 0 p)=t)).card := by decide +kernel
theorem fixed_count_1 : ∀ t : Word 2,fixedCount2 1 t=(Finset.univ.filter (fun p => (show Word 2 from label 1 p)=t)).card := by decide +kernel
theorem fixed_count_2 : ∀ t : Word 2,fixedCount2 2 t=(Finset.univ.filter (fun p => (show Word 2 from label 2 p)=t)).card := by decide +kernel
theorem fixed_count_3 : ∀ t : Word 2,fixedCount2 3 t=(Finset.univ.filter (fun p => (show Word 2 from label 3 p)=t)).card := by decide +kernel
theorem fixed_count_4 : ∀ t : Word 2,fixedCount2 4 t=(Finset.univ.filter (fun p => (show Word 2 from label 4 p)=t)).card := by decide +kernel
theorem fixed_count_5 : ∀ t : Word 2,fixedCount2 5 t=(Finset.univ.filter (fun p => (show Word 2 from label 5 p)=t)).card := by decide +kernel

theorem block_match {I : Type*} [Fintype I] [DecidableEq I] (E : Submodule F (I → F))
    (dim : Module.finrank F E=7) (dimQ : Module.finrank F ((I → F) ⧸ E)=2)
    (size : Fintype.card I=9) (dist : ∀ x∈E,x≠0 → 2≤hammingNorm x)
    (odd : ∃ x∈E,(hammingNorm x:F)=1) (fullE : ∀ i,∃ x : E,x.val i≠0)
    (proj : ∀ i j,i≠j → ∃ x : E,x.val i≠x.val j) :
    ∃ i : Fin 9,heavyN i=48 ∧ ∃ φ : Word 7 ≃ₗ[F] E,
      ∀ x : Fin 128,hammingNorm (φ (unpack x.val)).val=(modelWeights i)[x.val]! := by
  classical
  let H := checkMap E dimQ
  let h (i : I) := H (Pi.single i 1)
  have nz : ∀ a,h a≠0 := check_column_nonzero dimQ dist
  have bound (j : Nat) (ne : (unpack j : Word 2)≠0) : 0<mult h (unpack j) ∧ mult h (unpack j)≤6 := by
    obtain ⟨l,u⟩ := blocks48 E H (check_ker E dimQ) nz odd fullE proj (unpack j) ne
    have s := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i : I => h i=unpack j)
    change mult h (unpack j)+_=_ at s
    rw [Finset.card_univ,size] at s
    change 0<mult h (unpack j) at l
    change 3≤(Finset.univ.filter (fun i : I => h i≠unpack j)).card at u
    change mult h (unpack j)+(Finset.univ.filter (fun i : I => h i≠unpack j)).card=9 at s
    exact ⟨l,by omega⟩
  obtain ⟨a1,a6⟩ := bound 1 (by decide)
  obtain ⟨b1,b6⟩ := bound 2 (by decide)
  obtain ⟨c1,c6⟩ := bound 3 (by decide)
  have total := (block_total h nz).trans size
  let a : Fin 10 := ⟨mult h (unpack 1),by omega⟩
  let b : Fin 10 := ⟨mult h (unpack 2),by omega⟩
  let c : Fin 10 := ⟨mult h (unpack 3),by omega⟩
  obtain ⟨i,p,counts⟩ := block_table a b c total a1 b1 c1 (by dsimp [a,b]; omega)
    (by dsimp [a,c]; omega) (by dsimp [b,c]; omega)
  have decode (t : Word 2) : mult h t=decode2 a b c t := by
    rcases (by decide : ∀ t : Word 2,t=0 ∨ t=unpack 1 ∨ t=unpack 2 ∨ t=unpack 3) t with rfl|rfl|rfl|rfl
    · have e : mult h 0=0 := by simp [mult,nz]
      rw [e]; change 0=if (0:Word 2)=unpack 1 then _ else _
      simp only [decode2,show ¬(0:Word 2)=unpack 1 by decide,show ¬(0:Word 2)=unpack 2 by decide,
        show ¬(0:Word 2)=unpack 3 by decide,ite_false]
    all_goals simp only [decode2,show (unpack 2:Word 2)≠unpack 1 by decide,
      show (unpack 3:Word 2)≠unpack 1 by decide,show (unpack 3:Word 2)≠unpack 2 by decide,ite_false,ite_true,a,b,c]
  let T := relabel2 p
  let P := T.toLinearMap.comp H
  have ker : P.ker=E := by simp [P,H,LinearMap.ker_comp,check_ker]
  have eq (t : Word 2) : mult (fun j : I => P (Pi.single j 1)) t=fixedCount2 i t := by
    obtain ⟨v,rfl⟩ := T.surjective t
    change mult (fun j : I => T (h j)) (T v)=_
    simp only [mult,T.injective.eq_iff]
    exact (decode v).trans (counts v)
  fin_cases i
  · refine ⟨0,rfl,identify_residual E dim 0 P ker ?_⟩
    intro t; refine (eq t).trans (fixed_count_0 t)
  · refine ⟨1,rfl,identify_residual E dim 1 P ker ?_⟩
    intro t; refine (eq t).trans (fixed_count_1 t)
  · refine ⟨2,rfl,identify_residual E dim 2 P ker ?_⟩
    intro t; refine (eq t).trans (fixed_count_2 t)
  · refine ⟨3,rfl,identify_residual E dim 3 P ker ?_⟩
    intro t; refine (eq t).trans (fixed_count_3 t)
  · refine ⟨4,rfl,identify_residual E dim 4 P ker ?_⟩
    intro t; refine (eq t).trans (fixed_count_4 t)
  · refine ⟨5,rfl,identify_residual E dim 5 P ker ?_⟩
    intro t; refine (eq t).trans (fixed_count_5 t)
end Binary57.Cost
