import Binary57.FiveImageParity
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def evenFunctional:Word 5→ₗ[F] F:=Binary60.dotLin (fun _=>1)
theorem evenFunctional_weight (x:Word 5):evenFunctional x=(wt x:F):=by
  simp only [evenFunctional,Binary60.dotLin,dot,LinearMap.coe_mk,AddHom.coe_mk,mul_one,wt,norm_eq_sum,Nat.cast_sum,ZMod.natCast_zmod_val]
theorem evenFunctional_nonzero:evenFunctional≠0:=by intro z; have h:=DFunLike.congr_fun z (Isotropic.unit 5 0); exact (by decide : evenFunctional (Isotropic.unit 5 0)≠0) h

theorem five_even_image (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (m:D.nConst=5) (even:∀ y,2∣D.aConst y):
    (D.siteEval m).range=evenFunctional.ker ∧ Fintype.card (D.constantMap.ker)=4:=by
  let f:=D.siteEval m
  have sub:f.range≤evenFunctional.ker:=by
    rintro _ ⟨x,rfl⟩; rw [LinearMap.mem_ker,evenFunctional_weight,D.site_weight]; exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even x)
  have dk:=Module.Dual.finrank_ker_add_one_of_ne_zero evenFunctional_nonzero; rw [Module.finrank_fin_fun] at dk
  have old:=D.constantMap.finrank_range_add_finrank_ker; rw [Module.finrank_fin_fun] at old
  have fdim:=f.finrank_range_add_finrank_ker; rw [Module.finrank_fin_fun] at fdim
  have ks:Module.finrank F f.ker=Module.finrank F D.constantMap.ker:=congrArg (fun K:Submodule F (Word 6)=>Module.finrank F K) (D.site_kernel m)
  have op:=D.five_image_dims hk hd ev ub m
  have upper:=Submodule.finrank_mono sub
  have dim:Module.finrank F D.constantMap.ker=2:=by omega
  have rd : Module.finrank F f.range = Module.finrank F evenFunctional.ker := by omega
  refine ⟨Submodule.eq_of_le_of_finrank_eq sub rd,?_⟩
  rw [Module.card_eq_pow_finrank (K:=F),dim]; decide

theorem five_singular_lift (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (m:D.nConst=5) (even:∀ y,2∣D.aConst y) (v:Word 5) (par:2∣wt v):
    ∃ y:Word 6,D.siteEval m y=v ∧ D.qBase y=0:=by
  let f:=D.siteEval m; let K:=D.constantMap.ker
  obtain ⟨im,size⟩:=D.five_even_image hk hd ev ub m even
  have inside:v∈f.range:=by rw [show f.range=evenFunctional.ker from im,LinearMap.mem_ker,evenFunctional_weight]; exact (ZMod.natCast_eq_zero_iff _ 2).mpr par
  obtain ⟨y,fy⟩:=inside
  by_contra! no
  have one (x:Word 6) (eq:f x=v):D.qBase x=1:=(Binary60.Low.bitCases _).resolve_left (no x eq)
  let t:K→+F:=((D.quotientPair y).comp K.subtype).toAddMonoidHom
  have non (x:K) (nz:x≠0):t x=1:=by
    have q:=D.kernel_anisotropic hk hd ev ub m x.val x.property (fun a=>nz (Subtype.ext a))
    have zero:f x.val=0:=LinearMap.mem_ker.mp (D.site_kernel m ▸ x.property)
    have eq:f (x.val+y)=v:=by rw [map_add,zero,zero_add,fy]
    have e:=one _ eq; rw [D.base_add ev,q,one y fy] at e
    exact (by decide : ∀ a:F,1+1+a=1 → a=1) _ e
  have row (x:K):sign (t x)=2*(if x=0 then (1:ℤ) else 0)-1:=by
    by_cases z:x=0
    · subst x; simp [sign]
    · rw [non x z,if_neg z]; decide
  have total:=char_sum t; change Fintype.card K=4 at size
  simp only [row,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul,mul_one] at total
  split_ifs at total <;> norm_num at total
end Binary57.Chart
