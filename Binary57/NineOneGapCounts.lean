import Binary57.NineOneSignedBuckets
import Binary57.FourCharacterAlignment
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks AffineOmega
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

noncomputable def doubleCount {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D):ℕ :=
  (Finset.univ.filter (fun y:Word 4=>M.bucket y=2)).card

noncomputable def gap {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D) (y:Word 4):ℤ :=
  |D.layerMass (M.e (bits2 0 1,y))-D.layerMass (M.e (bits2 1 1,y))|

theorem card_alignment (j:Fin 4→Fin 6) (hj:Function.Injective j) (a:Word 3):
    (Finset.univ.filter (fun x:Word 4=>alignment (omegaPoint ∘ j) x=a)).card=2 := by
  let B:=alignment (omegaPoint ∘ j)
  have o:=alignment_onto j hj
  obtain ⟨u,hu⟩:=o a
  have n:Module.finrank F B.ker=1:=by
    have t:=B.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr o,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at t
    omega
  let E:{x:Word 4 // B x=a}≃B.ker:=
    { toFun:=fun x=>⟨x.val-u,by
        rw [LinearMap.mem_ker,map_sub,x.property,hu,sub_self]⟩
      invFun:=fun x=>⟨x.val+u,by rw [map_add,LinearMap.mem_ker.mp x.property,hu,zero_add]⟩
      left_inv:=fun x=>Subtype.ext (sub_add_cancel _ _)
      right_inv:=fun x=>Subtype.ext (add_sub_cancel_right _ _) }
  have r:Fintype.card B.ker=2:=by
    rw [Module.card_eq_pow_finrank (K:=F),n]
    decide
  rw [←Fintype.card_subtype]
  exact (Fintype.card_congr E).trans r

theorem unit_signed (s:Word 4):
    |∑ i:Fin 4,sign (s i)|=4 ↔ ∀ i:Fin 3,s i.succ=s 0 :=
  (by decide +kernel : ∀ s:Word 4,|∑ i:Fin 4,sign (s i)|=4 ↔ ∀ i:Fin 3,s i.succ=s 0) s

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem gap_counts (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (six:D.aConst M.G.z=6) :
    let d:=M.doubleCount
    (d=1 ∨ d=2) ∧ (∀ y:Word 4,M.gap y≤6-2*(d:ℤ)) ∧
      (Finset.univ.filter (fun y:Word 4=>M.gap y=4)).card=(if d=1 then 2 else 0) := by
  dsimp only
  let S:=Finset.univ.filter (fun w:Word 4=>M.bucket w=1)
  let d:=M.doubleCount
  have D12:d=1 ∨ d=2:=M.six_double_count hk hd ev hf hi br hr m six
  have ⟨cs,rest⟩:=M.signed_support ev hf hi hr ((M.phase_filter_size ev hr).trans six)
  change S.card+2*d=6 at cs
  have a1 (w:Word 4) (mw:w∈S):|M.signedBin w|=1 := by
    have f:=M.signed_bin_cases ev hf hi hr w
    rwa [if_pos (Finset.mem_filter.mp mw).2] at f
  have I (y:Word 4):M.gap y=|∑ w∈S,M.signedBin w*sign (wPair w y)|:=by
    rw [gap,M.outside_gap_formula hk ev br hr m,abs_neg,transform4]
    congr 1
    conv_lhs => enter [2,w]; rw [rest w]
    simp only [ite_mul,zero_mul,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rfl
  have B (y:Word 4):M.gap y≤6-2*(d:ℤ):=by
    rw [I,abs_le]
    have t (w:Word 4) (mw:w∈S):|M.signedBin w*sign (wPair w y)|=1:=by
      rw [abs_mul,a1 w mw,show ∀ b:F,|sign b|=1 by decide,mul_one]
    constructor
    · have q:=Finset.sum_le_sum (s:=S) (fun w mw=>(abs_le.mp ((t w mw).le)).1)
      simp only [Finset.sum_const,nsmul_eq_mul,mul_neg, mul_one] at q
      omega
    · have q:=Finset.sum_le_sum (s:=S) (fun w mw=>(abs_le.mp ((t w mw).le)).2)
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at q
      omega
  refine ⟨D12,B,?_⟩
  change (Finset.univ.filter (fun y:Word 4=>M.gap y=4)).card=(if d=1 then 2 else 0)
  rcases D12 with d1|d2
  · have c : Fintype.card S=4:=by rw [Fintype.card_coe]; omega
    let e:Fin 4≃S:=(Fintype.equivFinOfCardEq c).symm
    let w (i:Fin 4):Word 4:=(e i).val
    have W (i:Fin 4):∃ j:Fin 6,omegaPoint j=w i:=by
      have p:M.bucket (w i)=1:=(Finset.mem_filter.mp (e i).property).2
      obtain ⟨u,mu⟩:=Finset.card_pos.mp (show 0<(M.binSet (w i)).card by change 0<M.bucket (w i); omega)
      obtain ⟨inM,eq⟩:=Finset.mem_filter.mp mu
      apply (omega_exact _).mp
      rw [←eq]
      exact M.bin_omega hk ev br hr u inM
    choose j law using W
    have jI:Function.Injective j:=by
      intro a b eq
      apply e.injective
      apply Subtype.ext
      change w a=w b
      rw [←law,←law,eq]
    let s (i:Fin 4):F := if M.signedBin (w i)=1 then 0 else 1
    have ss (i:Fin 4):M.signedBin (w i)=sign (s i):=by
      have h:=a1 _ (e i).property
      have eq : M.signedBin (w i)=1 ∨ M.signedBin (w i)=-1 := by
        by_cases nonneg:0≤M.signedBin (w i)
        · rw [abs_of_nonneg nonneg] at h
          exact Or.inl h
        · rw [abs_of_neg (lt_of_not_ge nonneg)] at h
          omega
      unfold s
      rcases eq with b|b <;> rw [b] <;> decide
    let c (i:Fin 3):F:=s 0+s i.succ
    have val (y:Word 4):M.gap y=4 ↔ alignment (omegaPoint ∘ j) y=c := by
      rw [I]
      have row:(∑ w∈S,M.signedBin w*sign (wPair w y))=
          ∑ i:Fin 4,sign (s i+wPair (w i) y):=by
        rw [←Finset.sum_coe_sort S (fun w=>M.signedBin w*sign (wPair w y))]
        symm
        exact Fintype.sum_equiv e _ _ (fun i=>by rw [sign_add,←ss])
      rw [row,unit_signed]
      have row (i:Fin 3):alignment (omegaPoint ∘ j) y i=wPair (w 0) y+wPair (w i.succ) y:=by
        rw [alignment_rule]
        change wPair (omegaPoint (j 0)+omegaPoint (j i.succ)) y=_
        rw [law,law,wPair_addL]
      constructor
      · intro a
        funext i
        rw [row]
        exact (by decide : ∀ k l m n:F,l+n=k+m→m+n=k+l) _ _ _ _ (a i)
      · intro a i
        have t:=congrFun a i
        rw [row] at t
        exact (by decide : ∀ k l m n:F,m+n=k+l→l+n=k+m) _ _ _ _ t
    simp only [d1,if_pos rfl,val]
    exact card_alignment j jI c
  · rw [if_neg (by omega : d≠1)]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w h
    have z:= B w
    have t: M.gap w=4:=(Finset.mem_filter.mp h).2
    omega

end Binary57.Chart.OneProjection
