import Binary57.FiveEvenGramModel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks FiveAbstractGraph
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

theorem five_full_span_inj (hr:Module.finrank F (radical C)=2)
    (onto:Function.Surjective (D.siteEval m)) : Function.Injective (D.fiveSpan m) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro u z; funext i
  obtain ⟨y,hy⟩:=onto (Isotropic.unit 5 i)
  have h:=D.fiveSpan_pair m hr u y
  rw [z,map_zero,LinearMap.zero_apply,hy] at h
  have ax:dot u (Isotropic.unit 5 i)=u i:=by simp [dot,Isotropic.unit,Pi.single_apply,mul_ite]
  exact ax.symm.trans h.symm

theorem five_full_gram (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (onto:Function.Surjective (D.siteEval m)) :
    ∃ (j:Fin 3) (e:Equiv.Perm (Fin 5)),∀ a b,
      D.quotientPair (D.markedAt m (e a)) (D.markedAt m (e b))=entry (candidate j) a b := by
  let P (i j:Fin 5):F:=D.quotientPair (D.markedAt m i) (D.markedAt m j)
  let v:=encode P
  have sy (i j:Fin 5):P i j=P j i:=dot_comm _ _
  have alt (i:Fin 5):P i i=0:=Symplectic.alternating ev (D.word (D.markedAt m i) 0)
  let T:=D.siteEval m
  have row (a:Word 5):rows v a=T (D.fiveSpan m a) := by
    funext i
    rw [D.markedAt_eval m hr,show D.quotientPair (D.markedAt m i) (D.fiveSpan m a)=
      D.quotientPair (D.fiveSpan m a) (D.markedAt m i) from dot_comm _ _,D.fiveSpan_pair m hr]
    change (∑ j:Fin 5,entry (encode P) i j*a j)=dot a (D.siteEval m (D.markedAt m i))
    simp only [decode P alt sy,dot,D.markedAt_eval m hr,sy i,P,mul_comm]
  have r:Module.finrank F T.ker=1 := by
    have t:=T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at t
    omega
  obtain ⟨ns,ms,qs⟩:=D.five_full_sum hk hd ev br hr m onto
  have span : T.ker=Submodule.span F {D.markSum}:=by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (fun x b=>by
        obtain rfl:=Set.mem_singleton_iff.mp b
        exact (D.site_kernel m).symm ▸ ms)
    · rw [finrank_span_singleton ns,r]
  have eq : D.fiveSpan m (fun _=>1) = D.markSum := by
    simp only [fiveSpan,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,one_smul]
    exact D.markedAt_sum m
  have even:rows v (fun _=>1)=0 := by
    rw [row,eq]
    exact (show D.markSum∈T.ker from (D.site_kernel m).symm ▸ ms)
  have ker (a:Word 5) (h:rows v a=0) : a=0 ∨ a=(fun _=>1) := by
    rw [row] at h
    have mem:D.fiveSpan m a∈T.ker:=h
    rw [span,Submodule.mem_span_singleton] at mem
    obtain ⟨b,hb⟩:=mem
    rcases Binary60.Low.bitCases b with rfl|rfl
    · rw [zero_smul] at hb
      exact Or.inl ((D.five_full_span_inj m hr onto) (hb.symm.trans (map_zero _).symm))
    · rw [one_smul,←eq] at hb; exact Or.inr ((D.five_full_span_inj m hr onto) hb.symm)
  obtain ⟨j,e,jlaw⟩:=graph_models v even ker
  refine ⟨j,e,fun a b=>?_⟩
  exact (decode P alt sy _ _).symm.trans (jlaw a b)

end Binary57.Chart
