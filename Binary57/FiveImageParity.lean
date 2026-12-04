import Binary57.HyperSevenClosed
import Binary57.MarkSum
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem site_kernel {n} (m:D.nConst=n) : (D.siteEval m).ker=D.constantMap.ker := by
  ext x; constructor
  · intro h; apply (LinearMap.mem_ker).mpr; funext i; obtain ⟨j,rfl⟩:=(D.siteIndex m).surjective i
    exact congrFun (LinearMap.mem_ker.mp h) j
  · intro h; apply (LinearMap.mem_ker).mpr; funext j
    exact congrFun (LinearMap.mem_ker.mp h) (D.siteIndex m j)

theorem proper_five_even (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5) (notfull:¬Function.Surjective (D.siteEval m)) : ∀ y,2∣D.aConst y := by
  let f:=D.siteEval m; let V:=f.range; let K:=f.ker
  have r:=f.finrank_range_add_finrank_ker; rw [Module.finrank_fin_fun] at r
  have lt:Module.finrank F V<5:=by
    by_contra! h; apply notfull; apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank F V=Module.finrank F (Word 5)
    have u:=Submodule.finrank_le V; rw [Module.finrank_fin_fun] at u ⊢; omega
  have old:=D.constantMap.finrank_range_add_finrank_ker; rw [Module.finrank_fin_fun,←D.site_kernel m] at old
  have opts:=D.five_image_dims hk hd ev ub m
  have four: Module.finrank F V=4:=by change Module.finrank F V+Module.finrank F K=6 at r; change _+Module.finrank F K=6 at old; omega
  have two:Module.finrank F K=2:=by change Module.finrank F V+Module.finrank F K=6 at r; omega
  have size:Fintype.card K=4:=by rw [Module.card_eq_pow_finrank (K:=F),two]; decide
  obtain ⟨L,nl,van⟩:=vanishing_check V lt
  have sub:V≤L.ker:=fun x hx=>van x hx
  have eq:V=L.ker:=by
    apply Submodule.eq_of_le_of_finrank_eq sub
    have d:=Module.Dual.finrank_ker_add_one_of_ne_zero nl
    change Module.finrank F L.ker+1=Module.finrank F (Word 5) at d; rw [Module.finrank_fin_fun] at d; omega
  have units (i:Fin 5) : L (Isotropic.unit 5 i)=1:=by
    apply (Binary60.Low.bitCases _).resolve_left; intro z
    have inside:Isotropic.unit 5 i∈V:=eq ▸ z
    obtain ⟨y,fy⟩:=inside
    have one (x:Word 6) (h:f x=Isotropic.unit 5 i) : D.qBase x=1 := by
      have wt1:wt (f x)=1:=by rw [h]; exact (by decide : ∀ i:Fin 5,wt (Isotropic.unit 5 i)=1) i
      have nz:x≠0:=by rintro rfl; rw [map_zero] at wt1; simp [wt] at wt1
      have fl:=D.fibre_floor hk hd ev ub x nz
      change wt (D.siteEval m x)=1 at wt1; rw [D.site_weight] at wt1
      rcases Binary60.Low.bitCases (D.qBase x) with q|q
      · rw [q,ZMod.val_zero,m,wt1] at fl; omega
      · exact q
    let t:K→+F:=((D.quotientPair y).comp K.subtype).toAddMonoidHom
    have val (x:K) (nz:x≠0) : t x=1 := by
      have kx:x.val∈D.constantMap.ker:=D.site_kernel m ▸ x.property
      have q:=D.kernel_anisotropic hk hd ev ub m x.val kx (fun e=>nz (Subtype.ext e))
      have same : f (x.val+y)=Isotropic.unit 5 i:=by rw [map_add,show f x.val=0 from x.property,zero_add,fy]
      have v:=one _ same; rw [D.base_add ev,q,one y fy] at v
      exact (by decide : ∀ t:F,1+1+t=1 → t=1) _ v
    have row (x:K) : sign (t x)=2*(if x=0 then (1:ℤ) else 0)-1 := by
      by_cases zero:x=0
      · subst x; simp [sign]
      · rw [val x zero,if_neg zero]; decide
    have s:=char_sum t; simp only [row,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul,mul_one] at s
    split_ifs at s <;> norm_num at s
  intro y; apply (ZMod.natCast_eq_zero_iff _ 2).mp
  have s:=congrArg L (Isotropic.decompose (f y))
  rw [map_sum] at s; simp only [map_smul,units,smul_eq_mul,mul_one,van _ ⟨y,rfl⟩] at s
  rw [←D.site_weight m y]; simpa only [wt,norm_eq_sum,Nat.cast_sum,ZMod.natCast_zmod_val] using s

theorem small_five_even (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44) : ∀ y,2∣D.aConst y := by
  by_cases k:2≤(nonsing C).card
  · exact (D.two_force_even hk hd ev hf hi top (by omega) hr (Or.inl m) k).2
  apply D.proper_five_even hk hd ev (by omega) m; intro onto
  let f:=D.siteEval m
  have two:Fintype.card f.ker=2:=by
    have h:=f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at h
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F f.ker=1 by omega]; decide
  let S:=D.singularSites.filter (fun z=>D.aConst z=2)
  let T:=Finset.univ.filter (fun x:Word 5=>wt x=2)
  have map:∀ x∈S,f x∈T:=fun x hx=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(D.site_weight m x).trans (Finset.mem_filter.mp hx).2⟩
  have bound (w:Word 5) (_:w∈T) : (S.filter (fun x=>f x=w)).card≤2:=by
    obtain ⟨v,rfl⟩:=onto w
    have card:=Fintype.card_congr (f.toAddMonoidHom.fiberEquivKer v)
    have equiv : {u:Word 6 // f u=f v} ≃ f.ker := (f.toAddMonoidHom.fiberEquivKer v)
    have card' := (Fintype.card_congr equiv).trans two
    let U:=Finset.univ.filter (fun x:Word 6=>f x=f v)
    have eq:U.card=2:=by simpa only [U,Fintype.card_subtype] using card'
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans eq.le
  have count:=Finset.card_eq_sum_card_fiberwise map
  have up:=Finset.sum_le_sum (s:=T) bound
  rw [←count,Finset.sum_const,show T.card=10 by decide,nsmul_eq_mul] at up
  have low:=D.frequent_min hk hd ev hf hi branch hr 2 m; rw [m] at low; change _≤(S.card:ℤ) at low; omega
end Binary57.Chart
