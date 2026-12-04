import Binary57.ExceptionTotals
import Binary57.ResidualAffineSum
namespace Binary57.Marks.ExceptionPlane
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (A:ExceptionPlane C)

theorem four_lifts (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=120) (hr:Module.finrank F (radical C)=0)
    (k:(nonsing C).card=8) (top:∀ x:C,wt x.val≤44) :
    ∃ v:Fin 4→A.H,Function.Injective v ∧ ∀ i,A.inc (v i)∈goods C := by
  obtain ⟨S,sub,card⟩:=Finset.exists_subset_card_eq (A.near_card hk hd ev hf hi br hr k)
  let f:Fin 4 ≃ S:=(Fintype.equivFinOfCardEq (show Fintype.card S=4 by simpa using card)).symm
  let w (i:Fin 4):C:=(f i).val
  have mem (i:Fin 4):w i∈neighbors (markedWords C) A.c:=sub (f i).property
  have wi:Function.Injective w := Subtype.val_injective.comp f.injective
  have point (i:Fin 4):(w i).val A.p=0 := ((A.represents _).symm.trans (dot_comm _ _)).trans
    (Finset.mem_filter.mp (mem i)).2.2
  let v (i:Fin 4):A.H:=⟨(w i).val,hyper_member.mpr ⟨(w i).property,point i⟩⟩
  refine ⟨v,fun i j h=>wi (congrArg A.inc h),fun i=>?_⟩
  obtain ⟨m,ne,_⟩:=Finset.mem_filter.mp (mem i)
  obtain ⟨p,mp,rp⟩:=Finset.mem_image.mp m
  rcases good_or_bad hk hd ev hf hi top p mp with bad|g
  · have eq:=exception_unique hd bad (show Exceptional A.p A.c from ⟨A.cw,A.e,A.d,A.ew,A.dw,A.sum,A.ep,A.dp⟩)
    exact False.elim (ne (rp.symm.trans eq.2))
  · change w i∈goods C
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨mp,g⟩,rp⟩

theorem projection_sum (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (v:Fin 4→A.H) (inj:Function.Injective v) (good:∀ i,A.inc (v i)∈goods C) :
    A.imageWord (v 0+v 1+v 2+v 3)=0 := by
  obtain ⟨_,_,_,par⟩:=A.residual_data hk hd ev hf hi
  have one (i:Fin 4):dot (v i).val A.e.val=1:=A.neighbor_line hr _ (good i)
  have hull i:=A.neighbor_hull ev par (v i) (good i) (one i)
  have q1:halfBit (A.imageWord A.eH).val=1 := by
    change ((wt (A.imageWord A.eH).val/2:ℕ):F)=1; rw [A.residual_high_weight]; decide
  have inj' : Function.Injective (A.imageWord ∘ v) := by
    intro i j h; by_contra ne
    exact A.distinct_images hd ev _ _ (good i) (good j) (inj.ne ne) h
  let q:=Thirty.radHalf A.E par
  let e:radical A.E:=⟨A.imageWord A.eH,A.high_rad par⟩
  have nz:q≠0:=fun h=>zero_ne_one ((DFunLike.congr_fun h e).symm.trans q1)
  have eq := affine_on_submodule (radical A.E) q (A.residual_hull hk hd ev hf hi) nz
    (A.residualLine hd) (A.imageWord ∘ v) inj' (fun i=>(hull i).2) (fun i=>(hull i).1)
    (fun i=>(A.residualLine_at hd (v i)).trans (one i))
  simpa only [map_add,Function.comp_apply] using eq

theorem lift_sum (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (v:Fin 4→A.H) (inj:Function.Injective v) (good:∀ i,A.inc (v i)∈goods C) :
    v 0+v 1+v 2+v 3=0 := by
  rcases A.kernel_cases hd _ (A.projection_sum hk hd ev hf hi hr v inj good) with zero|bad
  · exact zero
  obtain ⟨j⟩:Nonempty (M ≃ₗ[F] C):=FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hk.symm)
  have eq:=congrArg (fun x:A.H=>evalHalf j ev (A.inc x)) bad
  have row (i:Fin 4):evalHalf j ev (A.inc (v i))=1:=good_on_half hk ev hr j _ (in_goods (good i))
  simp only [map_add,row,show A.inc A.cH=A.c from rfl,A.on_half hk hd ev hf hr j] at eq
  exact False.elim ((by decide : ¬(1:F)+1+1+1=1) eq)
end Binary57.Marks.ExceptionPlane
