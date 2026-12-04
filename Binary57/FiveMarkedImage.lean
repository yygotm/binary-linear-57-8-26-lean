import Binary57.FiveSingularLift
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem five_marked_even (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44) (ub:delta C≠128)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5) (pos:(nonsing C).Nonempty):
    D.markSum=0 ∧ ∀ y,2∣D.aConst y := by
  obtain ⟨p,mp⟩:=pos
  obtain ⟨G,hp⟩:=D.goodPoint_at hk hd ev hf hi top ub p mp
  have even:∀ y,2∣D.aConst y:=by
    apply D.proper_five_even hk hd ev ub m; intro onto
    let i:Fin 5:=(D.siteIndex m).symm ⟨p,marked_group D hr ▸ (Finset.mem_filter.mp mp).1⟩
    obtain ⟨j,nj⟩:=exists_ne i
    obtain ⟨y,hy⟩:=onto (Isotropic.unit 5 j)
    have wt1:D.aConst y=1:=by rw [←D.site_weight m,hy]; exact (by decide : ∀ j:Fin 5, wt (Isotropic.unit 5 j)=1) j
    have read: (D.word y 0).val p=0:=by
      have t:=congrFun hy i
      change (D.word y 0).val ((D.siteIndex m) i).val=_ at t
      have idx:((D.siteIndex m) i).val=p:=congrArg Subtype.val ((D.siteIndex m).apply_symm_apply _)
      rw [idx] at t; exact t.trans ((by decide : ∀ j i:Fin 5,j≠i → Isotropic.unit 5 j i=0) j i nj)
    have b:=D.eval_parity hr y
    rw [wt1,Nat.cast_one] at b
    rcases D.good_sum_line hk ev ub hr (Or.inl m) G with zero|eq
    · rw [zero,map_zero,LinearMap.zero_apply] at b; exact one_ne_zero b
    · rw [eq,←G.zero_at ev y 0,hp,read] at b; exact one_ne_zero b
  refine ⟨?_,even⟩; apply D.quotientPair_inj hr; apply LinearMap.ext; intro y
  rw [map_zero,LinearMap.zero_apply,←D.eval_parity hr]; exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even y)

noncomputable def node {n} (m:D.nConst=n) (i:Fin n):Word 6 := D.frequency ((D.siteIndex m) i).val

theorem node_read {n} (hr:Module.finrank F (radical C)=2) (m:D.nConst=n) (i:Fin n) (y:Word 6):
    D.siteEval m y i=D.quotientPair (D.node m i) y := by
  let a:=D.siteIndex m i
  exact D.phase_frequency a.val (Finset.mem_filter.mp (show a.val∈selected C by rw [marked_group D hr]; exact a.property)).2 y

theorem node_sum {n} (m:D.nConst=n) : ∑ i,D.node m i=D.markSum := by
  unfold node markSum
  exact ((D.siteIndex m).sum_comp (fun i:D.group 0=>D.frequency i.val)).trans (Finset.sum_coe_sort _ _)

theorem node_injective {n} (hr:Module.finrank F (radical C)=2) (hi:Function.Injective (column C)) (m:D.nConst=n) :
    Function.Injective (D.node m) := by
  intro i j eq; apply (D.siteIndex m).injective; apply Subtype.ext
  have mark (a:D.group 0):marked C a.val:=(Finset.mem_filter.mp (show a.val∈selected C by rw [marked_group D hr]; exact a.property)).2
  exact D.frequency_inj hi _ _ (mark _) (mark _) eq

theorem five_gram_rows (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (ub:delta C≠128) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=5) (even:∀ y,2∣D.aConst y) : Function.Injective (D.siteEval m ∘ D.node m) := by
  intro i j eq; by_contra ne
  let t:=D.node m i+D.node m j
  have nt:t≠0:=fun z=>ne (D.node_injective hr hi m ((add_eq_zero_iff_eq _ _).mp z))
  let K:=D.constantMap.ker
  have kt:t∈K:=by
    change t∈D.constantMap.ker; rw [←D.site_kernel m,LinearMap.mem_ker]; change D.siteEval m (D.node m i+D.node m j)=0
    rw [map_add,show D.siteEval m (D.node m i)=D.siteEval m (D.node m j) from eq]; exact (add_eq_zero_iff_eq _ _).mpr rfl
  let T:K:=⟨t,kt⟩
  have size:Fintype.card K=4:=(D.five_even_image hk hd ev ub m even).2
  have outside:∃ w:K,w∉({0,T}:Finset K):=by
    by_contra! h
    have sub:(Finset.univ:Finset K)⊆{0,T}:=fun w _=>h w
    have b:=Finset.card_le_card sub; rw [Finset.card_univ,size] at b
    have c:=Finset.card_insert_le 0 ({T}:Finset K); rw [Finset.card_singleton] at c; omega
  obtain ⟨w,hw⟩:=outside; simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
  have nw:w.val≠0:=fun e=>hw.1 (Subtype.ext e)
  have sum:w.val+t≠0:=fun e=>hw.2 (Subtype.ext ((add_eq_zero_iff_eq _ _).mp e))
  have iso:=D.kernel_anisotropic hk hd ev ub m
  have bad:=D.base_add ev w.val t
  rw [iso _ (K.add_mem w.property kt) sum,iso _ w.property nw,iso _ kt nt] at bad
  have ker:D.siteEval m w.val=0:=LinearMap.mem_ker.mp (D.site_kernel m ▸ w.property)
  have point (a:Fin 5):D.quotientPair (D.node m a) w.val=0:=(D.node_read hr m a w.val).symm.trans (congrFun ker a)
  change _=1+1+D.quotientPair (D.node m i+D.node m j) w.val at bad
  rw [map_add,LinearMap.add_apply,point,point] at bad; exact (by decide : (1:F)≠1+1+(0+0)) bad
end Binary57.Chart
