import Binary57.GoodFunctional
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

 

theorem seven_sum {C:BinaryCode 57} (hk:rank C=8)
    (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (c:C) (nz:c≠0) (v:Fin 7→C) (perp:∀ i,polarMap C c (v i)=0)
    (off:∀ i j,i≠j → polarMap C (v j) (v i)=1) :
    ∑ i,v i=0 ∨ ∑ i,v i=c := by
  let l := polarMap C c
  have inj := LinearMap.ker_eq_bot.mp ((polar_ker C).trans (Submodule.finrank_eq_zero.mp hr))
  have ne : l≠0 := fun z => nz (inj (z.trans (map_zero _).symm))
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ne
  let V : Word 7 →ₗ[F] C := ∑ i,(LinearMap.proj i).smulRight (v i)
  have eval (u:Word 7) : V u=∑ i,u i • v i := by simp [V,LinearMap.sum_apply,LinearMap.smulRight_apply]
  let G := V.coprod ((LinearMap.id : F →ₗ[F] F).smulRight c)
  have val (u:Word 7) (a:F) : G (u,a)=V u+a • c := rfl
  have below : G.range≤l.ker := by
    rintro _ ⟨⟨u,a⟩,rfl⟩
    rw [LinearMap.mem_ker,val,eval,map_add,map_sum,map_smul,show l c=0 from Symplectic.alternating ev c,smul_zero,add_zero]
    apply Finset.sum_eq_zero; intro i _; rw [map_smul,show l (v i)=0 from perp i,smul_zero]
  have r := Submodule.finrank_mono below
  have ranknull := G.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self] at ranknull
  change Module.finrank F C=8 at hk
  have nonzero : G.ker≠⊥ := by intro e; rw [e,finrank_bot] at ranknull; omega
  obtain ⟨⟨u,a⟩,mem,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  have zero : V u+a • c=0 := mem
  have gram (i:Fin 7) : ∑ j,u j*(if j=i then 0 else 1)=0 := by
    have h := congrArg (polarMap C (v i)) zero
    rw [map_zero,map_add,map_smul,eval,map_sum] at h
    have p : polarMap C (v i) c=0 := (dot_comm _ _).trans (perp i)
    rw [p,smul_zero,add_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl; intro j _; rw [map_smul]
    by_cases e:j=i
    · subst j; rw [if_pos rfl,show polarMap C (v i) (v i)=0 from Symplectic.alternating ev _]; rfl
    · rw [if_neg e,off j i e]; rfl
  have all (i:Fin 7) : u i=∑ j,u j := by
    have h:=gram i
    have eq (j:Fin 7) : u j=u j*(if j=i then 0 else 1)+(if j=i then u i else 0) := by by_cases e:j=i <;> simp [e]
    conv_rhs => rw [Finset.sum_congr rfl (fun j _ => eq j),Finset.sum_add_distrib,h,zero_add]
    simp
  rcases Binary60.Low.bitCases (∑ j,u j) with b|b
  · have u0 : u=0 := funext (fun i => (all i).trans b)
    rw [u0,map_zero,zero_add] at zero
    rcases Binary60.Low.bitCases a with a0|a1
    · exact (n (Prod.ext u0 a0)).elim
    · rw [a1,one_smul] at zero; exact (nz zero).elim
  · rw [eval] at zero
    simp_rw [fun i => (all i).trans b,one_smul] at zero
    rcases Binary60.Low.bitCases a with a0|a1
    · rw [a0,zero_smul,add_zero] at zero; exact Or.inl zero
    · rw [a1,one_smul] at zero
      exact Or.inr (Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val zero)))

end Binary57.Marks
