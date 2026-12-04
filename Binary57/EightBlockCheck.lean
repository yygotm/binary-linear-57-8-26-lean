import Binary57.ExcessEvaluation
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000
variable {C:BinaryCode 57} (D:Chart C 6 2)

abbrev fullEight : Word 8:=fun _=>1

theorem nonzero_check_lower (T:ExcessEvaluation D 8) (hr:Module.finrank F (radical C)=2)
    (a:Word 8) (ane:a≠0) (h:∀ x:Word 6,dot a (T.eval x)=0) : 3≤wt a := by
  have row:combinePoints T.point a=0:=by
    apply D.quotientPair_inj hr
    rw [map_zero]
    apply LinearMap.ext
    intro x
    rw [D.eval_combine]
    exact h x
  rw [combine_eq] at row
  let U:=Finset.univ.filter (fun i:Fin 8=>a i=1)
  have eq (i:Fin 8):a i=if i∈U then 1 else 0:=by
    rcases Binary60.Low.bitCases (a i) with b|b <;> simp [U,b]
  have v:(∑ i∈U,T.point i)=0:=by
    simp only [eq,ite_smul,one_smul,zero_smul,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at row
    exact row
  have size:U.card=wt a:=by
    change U.card=(Finset.univ.filter (fun i=>a i≠0)).card
    apply congrArg Finset.card
    ext i
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (by decide : ∀ a:F,a=1 ↔ a≠0) _
  by_contra! small
  rcases (show U.card=0 ∨ U.card=1 ∨ U.card=2 by omega) with e|e|e
  · have dead:U=∅:=Finset.card_eq_zero.mp e
    apply ane
    funext i
    rw [eq,dead]
    rfl
  · obtain ⟨i,h⟩:=Finset.card_eq_one.mp e
    rw [h,Finset.sum_singleton] at v
    exact T.nonzero i v
  · obtain ⟨i,j,d,h⟩:=Finset.card_eq_two.mp e
    rw [h,Finset.sum_pair d] at v
    exact d (T.inj ((add_eq_zero_iff_eq _ _).mp v))

theorem eight_parity (x:Word 8):dot fullEight x=(wt x:F):=by
  rw [wt,norm_eq_sum,Nat.cast_sum]
  simp only [dot,fullEight,one_mul,ZMod.natCast_zmod_val]

theorem complement_weight (x:Word 8):wt (x+fullEight)=8-wt x:=by
  have pt (i:Fin 8):((x i+1).val)+(x i).val=1:=(by decide : ∀ a:F,(a+1).val+a.val=1) _
  simp only [wt,norm_eq_sum,Pi.add_apply]
  have t:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>pt i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_one] at t
  exact Nat.eq_sub_of_add_eq t

theorem eight_blocks (T:ExcessEvaluation D 8) (hr:Module.finrank F (radical C)=2)
    (inj:Function.Injective T.eval) (even:∀ x,2∣wt (T.eval x)) :
    ∃ a:Word 8,(wt a=3 ∨ wt a=4) ∧
      ∀ y:Word 8, y∈T.eval.range ↔ dot a y=0 ∧ dot fullEight y=0 := by
  let R:=T.eval.range
  have r:Module.finrank F R=6:=by rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]
  let b:Word 8→ₗ[F] F:=Binary60.dotLin fullEight
  have b0 (x:Word 6):b (T.eval x)=0:=by
    change dot (T.eval x) fullEight=0
    rw [dot_comm,eight_parity]
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even x)
  have bn:b≠0:=by
    intro e
    have f:=DFunLike.congr_fun e (unit 8 0)
    change dot (unit 8 0) fullEight=0 at f
    exact (by decide : dot (unit 8 0) fullEight≠0) f
  have bdim:Module.finrank F b.ker=7:=by
    have sr:Function.Surjective b:=LinearMap.surjective_iff_ne_zero.mpr bn
    have c:=b.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sr,finrank_top,Module.finrank_self,Module.finrank_fin_fun] at c
    omega
  have inc:R≤b.ker:=by
    rintro y ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (b0 x)
  obtain ⟨v,vb,nv⟩:∃ v∈b.ker,v∉R:=by
    by_contra! h
    have z:R=b.ker:=le_antisymm inc h
    rw [z,bdim] at r
    omega
  have proper:R≠⊤:=by
    intro z
    exact nv (z ▸ Submodule.mem_top)
  obtain ⟨l,lv,lr⟩:=Submodule.exists_le_ker_of_notMem (p:=R) nv
  have l1:l v≠0:=lv
  let a:Word 8:=fun i=>l (unit 8 i)
  have rep (x:Word 8):dot a x=l x:=by
    conv_rhs => rw [←decompose x]
    simp only [map_sum,map_smul,smul_eq_mul,a,dot,mul_comm]
  have az:a≠0:=by
    intro z
    have t:=rep v
    rw [z] at t
    exact l1 (by simpa [dot] using t.symm)
  have au:a+fullEight≠0:=by
    intro t
    have e:a=fullEight:=(add_eq_zero_iff_eq _ _).mp t
    have j:=rep v
    have q:=LinearMap.mem_ker.mp vb
    change dot v fullEight=0 at q
    rw [e,dot_comm] at j
    exact l1 (j.symm.trans q)
  have low:3≤wt a:=D.nonzero_check_lower T hr a az (fun x=>(rep _).trans (lr ⟨x,rfl⟩))
  have high:wt a≤5:=by
    have h:=D.nonzero_check_lower T hr (a+fullEight) au (fun x=>by
      rw [dot_add_left,rep]
      have a:=lr (show T.eval x∈R from ⟨x,rfl⟩)
      have q:=b0 x
      change dot (T.eval x) fullEight=0 at q
      rw [dot_comm fullEight,q]
      change l (T.eval x)+0=0
      exact (add_zero _).trans a)
    rw [complement_weight] at h
    omega
  have Rboth:R=l.ker⊓b.ker:=by
    apply Submodule.eq_of_le_of_finrank_eq (show R≤l.ker⊓b.ker from le_inf lr inc)
    have h:(l.comp b.ker.subtype) ≠ 0:=by
      intro w
      have e:=DFunLike.congr_fun w (⟨v,vb⟩:b.ker)
      exact l1 e
    have sr:=LinearMap.surjective_iff_ne_zero.mpr h
    have rk:Module.finrank F (l.comp b.ker.subtype).ker=6:=by
      have z:=(l.comp b.ker.subtype).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr sr,finrank_top,Module.finrank_self,bdim] at z
      omega
    rw [r]
    have e:=Submodule.comapSubtypeEquivOfLe (inf_le_right : l.ker⊓b.ker≤b.ker)
    have j: (l.comp b.ker.subtype).ker=Submodule.comap b.ker.subtype (l.ker⊓b.ker):=by
      ext y
      simp [LinearMap.mem_ker,y.property]
    rw [j] at rk
    rw [←rk]
    exact LinearEquiv.finrank_eq e
  have both (y:Word 8): y∈R ↔ dot a y=0 ∧ dot fullEight y=0 := by
    rw [Rboth,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,rep,dot_comm fullEight]
    rfl
  by_cases w:wt a≤4
  · exact ⟨a,by omega,both⟩
  · refine ⟨a+fullEight,Or.inl (by rw [complement_weight]; omega),fun y=>?_⟩
    rw [both,dot_add_left]
    constructor
    · rintro ⟨h,k⟩; exact ⟨by rw [h,k,add_zero],k⟩
    · rintro ⟨h,k⟩; exact ⟨by rwa [k,add_zero] at h,k⟩

end Binary57.Chart
