import Binary57.SelectedPeriod
import Binary57.ResidualMatch
namespace Binary57.Thirty
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem weight_options {C : BinaryCode 30} (k : rank C=6) (hd : HasMinDistanceAtLeast C 14)
    (ev : ∀ x:C,2∣wt x.val) (x:C) :
    wt x.val ∈ [0,14,16,20,24,28,30] := by
  by_cases z : x=0
  · simp [z,wt]
  have ne : x.val≠0 := fun h => z (Subtype.ext h)
  have lo := hd _ x.property ne
  change 14≤wt x.val at lo
  have up := (weight_le_effective x).trans (effective_le C)
  have e := ev x
  have not18 (h : wt x.val=18) := no12_5_5 (residual_at_effective k hd (effective_le C) x h (by decide) (by decide))
  have not22 (h : wt x.val=22) := no8_5_3 (residual_at_effective k hd (effective_le C) x h (by decide) (by decide))
  have not26 (h : wt x.val=26) : False := by
    obtain ⟨K,t,_⟩ := residual_at_effective (k:=5) k hd (effective_le C) x h (by decide) (by decide)
    have b := Submodule.finrank_le K; rw [Module.finrank_fin_fun,show Module.finrank F K=5 from t] at b; omega
  change wt x.val≤30 at up
  exact (by decide : ∀ w:Fin 31,14≤w.val → 2∣w.val → w.val≠18 → w.val≠22 → w.val≠26 → w.val∈[0,14,16,20,24,28,30]) ⟨wt x.val,Nat.lt_succ_of_le up⟩ lo e not18 not22 not26

theorem triangle {n} (x y : Word n) : wt x+wt y+wt (x+y)≤2*n := by
  simp only [wt,norm_eq_sum,←Finset.sum_add_distrib]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin n) _ =>
    (by decide : ∀ a b:F,a.val+b.val+(a+b).val≤2) (x i) (y i))
  calc
    _ ≤ ∑ _i:Fin n,(2:ℕ) := h
    _ = _ := by simp [Nat.mul_comm]

theorem far {C : BinaryCode 30} (hd : HasMinDistanceAtLeast C 14) (x y:C) (xy:x≠y) :
    wt x.val+wt y.val≤46 := by
  have nz : (x+y).val≠0 := fun h => xy (Subtype.ext ((add_eq_zero_iff_eq _ _).mp h))
  have d := hd _ (x+y).property nz; have t := triangle x.val y.val
  change 14≤wt (x.val+y.val) at d; omega

def excess (x : Word 30) : ℤ := ((wt x:ℤ)-14)*(wt x-16)

theorem excess_total {C : BinaryCode 30} (hk : rank C=6) :
    ∑ x:C,excess x.val=416+32*dup C Finset.univ := by
  have m := signed_second C Finset.univ
  have h (x:C) : (signed Finset.univ x.val)^2=4*excess x.val+4 := by
    rw [signed_univ]; unfold excess wt; push_cast; ring
  simp_rw [h] at m
  have card : Fintype.card C=64 := by rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=6 from hk]; decide
  rw [Finset.sum_add_distrib,←Finset.mul_sum,hk] at m
  simp only [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Fintype.card_fin] at m
  omega

 
theorem even_outside {C : BinaryCode 30} (hk : rank C=6) (hd : HasMinDistanceAtLeast C 14)
    (c:C) (cw:wt c.val=24) (x:C) : 2∣hammingNorm (outsideL c x) := by
  let E := (outsideL c).range
  have small : wt c.val<2*14 := by omega
  have cn : c≠0 := by rintro rfl; simp [wt] at cw
  have ker : (outsideL c).ker=(puncture c.val C).ker := by
    ext y; simp only [LinearMap.mem_ker,←hammingNorm_eq_zero,outside_wt,wt]
  have r1 := (outsideL c).finrank_range_add_finrank_ker
  have r2 := (puncture c.val C).finrank_range_add_finrank_ker
  have res := residual_dimension hd c cn small
  rw [ker] at r1; change Module.finrank F C=6 at hk
  have dim : Module.finrank F E=5 := by change Module.finrank F (outsideL c).range=5; omega
  have q := Submodule.finrank_quotient_add_finrank E
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at q
  have len := outside_card c.val
  change _+wt c.val=30 at len
  have codim : Module.finrank F (((outside c.val) → F) ⧸ E)=1 := by omega
  have dist (y) (hy:y∈E) (nz:y≠0) : 2≤hammingNorm y := by
    obtain ⟨z,rfl⟩ := hy
    have lo := residual_distance hd c (puncture c.val C z) ⟨z,rfl⟩ (by
      intro eq; apply nz; apply hammingNorm_eq_zero.mp; rw [outside_wt,eq]; rfl)
    rw [outside_wt]; change 14-wt c.val/2≤wt _ at lo; omega
  let P := checkMap E codim
  have unit (i : outside c.val) : P (Pi.single i 1) 0=1 := by
    have ne := check_column_nonzero codim dist i
    apply (Binary60.Low.bitCases _).resolve_left; intro eq
    apply ne; funext j; fin_cases j; exact eq
  have hx : P (outsideL c x)=0 := LinearMap.mem_ker.mp ((check_ker E codim).symm ▸ (show outsideL c x∈E from ⟨x,rfl⟩))
  have eq := congrFun (Cost.expand_check P (outsideL c x)) 0
  rw [hx] at eq; simp only [Finset.sum_apply,Pi.smul_apply,unit,smul_eq_mul,mul_one,Pi.zero_apply] at eq
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  rw [hammingNorm,Finset.card_filter]; push_cast
  convert eq.symm using 1
  exact Finset.sum_congr rfl (fun i _ => (by decide : ∀ b:F,(if b≠0 then (1:F) else 0)=b) _)

theorem maximal_outside {I : Type*} [Fintype I] (x : I → F)
    (h : hammingNorm x=Fintype.card I) : x=fun _ => 1 := by
  classical
  have eq : Finset.univ.filter (fun i => x i≠0)=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa [hammingNorm] using h.ge)
  funext i; apply (Binary60.Low.bitCases _).resolve_left
  have mem : i∈Finset.univ.filter (fun j => x j≠0) := eq.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp mem).2

theorem high_excluded {C : BinaryCode 30} (hk : rank C=6) (hd : HasMinDistanceAtLeast C 14)
    (ev : ∀ x:C,2∣wt x.val) (c:C) (high : wt c.val=24 ∨ wt c.val=28) : False := by
  have nz : c≠0 := by rintro rfl; simp [wt] at high
  let P := Finset.univ.filter (fun x:C => wt x.val=20)
  have unique : P.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have xw := (Finset.mem_filter.mp hx).2; have yw := (Finset.mem_filter.mp hy).2
    change wt x.val=20 at xw; change wt y.val=20 at yw
    have xc : x≠c := fun h => by subst x; omega
    have sum := far hd x c xc
    have cw : wt c.val=24 := by omega
    have target (z:C) (zw:wt z.val=20) : outsideL c z=fun _ => 1 := by
      have par := even_outside hk hd c cw z
      have h := projected_pair c z
      change wt z.val+wt (z+c).val=wt c.val+2*wt (puncture c.val C z) at h
      rw [←outside_wt] at h
      have dist := hd _ (z+c).property (show (z+c).val≠0 from fun e => by
        have v := (add_eq_zero_iff_eq _ _).mp e; have := congrArg wt v; omega)
      change 14≤wt (z+c).val at dist
      have len := outside_card c.val
      change _+wt c.val=30 at len
      apply maximal_outside
      have le : hammingNorm (outsideL c z)≤Fintype.card (outside c.val) :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ
      rw [Fintype.card_coe] at le ⊢; omega
    have eq := (target x xw).trans (target y yw).symm
    have ker := (outside_ker hd c nz (by omega) (x+y)).mp (by rw [map_add,eq]; funext i; exact (by decide : ∀ v:F,v+v=0) _)
    rcases ker with k|k
    · exact Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val k))
    · have h := projected_pair c x
      have eq' : x+c=y := by rw [←k]; apply Subtype.ext; funext i; exact (by decide : ∀ a b:F,a+(a+b)=b) _ _
      change wt x.val+wt (x+c).val=wt c.val+2*wt (puncture c.val C x) at h
      rw [eq'] at h
      rw [←outside_wt,target x xw] at h
      have six : hammingNorm (fun _ : outside c.val => (1:F))=6 := by
        have l := outside_card c.val; simp [hammingNorm,Fintype.card_coe] ; change _+wt c.val=30 at l; omega
      change wt x.val+wt y.val=wt c.val+2*hammingNorm (fun _ : outside c.val => (1:F)) at h; omega
  have row (x:C) : excess x.val≤(if x=0 then (224:ℤ) else 0)+(if x=c then (if wt c.val=24 then 80 else 168) else 0)+(if x∈P then 24 else 0) := by
    by_cases z : x=0
    · simp [z,excess,wt,P,Ne.symm nz]
    by_cases a : x=c
    · subst x; rcases high with w|w <;> norm_num [w,excess,P,nz]
    have cap := far hd x c a; have lo := weight_options hk hd ev x
    have nn : wt x.val≠0 := fun h => z (Subtype.ext (hammingNorm_eq_zero.mp h))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at lo
    simp only [P,Finset.mem_filter,Finset.mem_univ,true_and,if_neg z,if_neg a,zero_add]
    rcases (show wt x.val=14 ∨ wt x.val=16 ∨ wt x.val=20 by omega) with w|w|w <;> norm_num [excess,w]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => row x)
  rw [excess_total hk] at total
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,←Finset.sum_filter,
    Finset.sum_const,Finset.card_univ,Finset.filter_mem_eq_inter,Finset.univ_inter,nsmul_eq_mul] at total
  have dp : 0≤dup C Finset.univ := Int.natCast_nonneg _
  rcases high with w|w
  · rw [w] at total; norm_num at total; omega
  · have empty : P=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have t := (Finset.mem_filter.mp hx).2
      have ne : x≠c := by intro a; change wt x.val=20 at t; rw [a,w] at t; contradiction
      have f := far hd x c ne; change wt x.val=20 at t; omega
    rw [w,empty] at total; norm_num at total; omega
end Binary57.Thirty
