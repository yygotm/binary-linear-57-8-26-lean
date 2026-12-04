import Binary57.FiveSingularLift
import Binary57.ThreeShortenings
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem quadratic_two_hole (hk:rank C=8) (hf:full C) (hi:Function.Injective (column C))
    (p j:Fin 57) (ne:p≠j) (f:C→F) (deg:degreeLE 2 f)
    (off:∀ x:C,x.val p=0 ∨ x.val j=0 → f x=0) (z:C) (pz:z.val p=1) (jz:z.val j=1) (fz:f z=0):
    ∀ x,f x=0:=by
  by_contra! nz; have lower:=minimum_mass 2 f deg nz
  have char (a:Fin 57):(∑ x:C,sign (x.val a))=0:=(char_sum (column C a)).trans (if_neg (hf a))
  have pair:(∑ x:C,sign (x.val p+x.val j))=0:=by
    have diff:column C p+column C j≠0:=by
      intro h; apply ne; apply hi; apply AddMonoidHom.ext; intro x
      exact (by decide : ∀ a b:F,a+b=0 → a=b) _ _ (DFunLike.congr_fun h x)
    exact (char_sum (column C p+column C j)).trans (if_neg diff)
  have row (x:C):4*((f x).val:ℤ)+4*Binary57.atom z x≤1-sign (x.val p)-sign (x.val j)+sign (x.val p+x.val j):=by
    by_cases eq:x=z
    · subst x; rw [fz,pz,jz]; simp only [Binary57.atom,ite_true]; decide
    · rw [Binary57.atom,if_neg eq,mul_zero,add_zero]
      exact (by decide : ∀ a b t:F,(a=0 ∨ b=0 → t=0) → 4*(t.val:ℤ)≤1-sign a-sign b+sign (a+b)) _ _ _ (off x)
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>row x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Binary57.atom,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,pair,char,Finset.sum_const,Finset.card_univ,card8 hk,nsmul_eq_mul,mul_one,←Nat.cast_sum] at all
  change 4*(mass f:ℤ)+_≤_ at all; rw [card8 hk] at lower; omega

theorem five_two_hole (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5) (even:∀ y,2∣D.aConst y)
    {p j:Fin 57} (mp:p∈nonsing C) (mj:j∈nonsing C) (ne:p≠j):
    ∃ y:Word 6,(D.word y 0).val p=1 ∧ (D.word y 0).val j=1 ∧ ∀ u,heightParity (D.word y u).val=0:=by
  let E:=D.siteIndex m
  let P:D.group 0:=⟨p,marked_group D hr ▸ (Finset.mem_filter.mp mp).1⟩
  let J:D.group 0:=⟨j,marked_group D hr ▸ (Finset.mem_filter.mp mj).1⟩
  let i:=E.symm P; let k:=E.symm J
  have ik:i≠k:=fun eq=>ne (congrArg Subtype.val (E.symm.injective eq))
  let v:=Isotropic.unit 5 i+Isotropic.unit 5 k
  have wt2:wt v=2:=(by decide : ∀ i j:Fin 5,i≠j → wt (Isotropic.unit 5 i+Isotropic.unit 5 j)=2) _ _ ik
  obtain ⟨y,image,q⟩:=D.five_singular_lift hk hd ev ub m even v (by rw [wt2])
  have nz:y≠0:=by rintro rfl; rw [map_zero] at image; rw [←image] at wt2; simp [wt] at wt2
  have a:D.aConst y=2:=by rw [←D.site_weight m,image,wt2]
  have get (I:D.group 0):(D.word y 0).val I.val=v (E.symm I):=by
    have h:=congrFun image (E.symm I)
    change (D.word y 0).val (E (E.symm I)).val=v (E.symm I) at h; rwa [E.apply_symm_apply] at h
  have val: v i=1 ∧ v k=1:=(by decide : ∀ i j:Fin 5,i≠j → (Isotropic.unit 5 i+Isotropic.unit 5 j) i=1 ∧
       (Isotropic.unit 5 i+Isotropic.unit 5 j) j=1) _ _ ik
  refine ⟨y,(get P).trans val.1,(get J).trans val.2,fun u=>?_⟩
  have sum:=D.heights_plane hk ev ub y; rw [m,a,q,ZMod.val_zero] at sum
  have non (u:Word 2):0≤D.ht y u:=height_nonneg_word hd ev _ (fun eq=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp eq)))
  have at0:=(Finset.sum_eq_zero_iff_of_nonneg (s:=(Finset.univ:Finset (Word 2))) (fun u _=>non u)).mp (show (∑ u,D.ht y u)=0 by omega) u (Finset.mem_univ _)
  change ((D.ht y u:ℤ):F)=0; rw [at0,Int.cast_zero]

theorem descend_at_two_five (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44) (ub:delta C≠128)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5) (many:2≤(nonsing C).card) (y:Word 6) (u:Word 2):
    heightParity (D.word y u).val=heightParity (D.word y 0).val:=by
  obtain ⟨p,mp,j,mj,ne⟩:=Finset.one_lt_card.mp (show 1<(nonsing C).card by omega)
  have even:=(D.two_force_even hk hd ev hf hi top ub hr (Or.inl m) many).2
  obtain ⟨t,a,b,zero⟩:=D.five_two_hole hk hd ev ub hr m even mp mj ne
  let f:=fun x:C=>heightParity x.val; let v:=D.word 0 u
  have per (p:Fin 57) (mp:p∈nonsing C) (x:C) (zx:x.val p=0):diff v f x=0:=by
    obtain ⟨G,hp⟩:=D.goodPoint_at hk hd ev hf hi top ub p mp
    have h:=D.good_root_period G.p G.z G.good (G.coordinate_zero ev) x (hp ▸ zx) u
    change heightParity (x+D.word 0 u).val-heightParity x.val=0; rw [h,sub_self]
  have add (z:Word 6):D.word z 0+v=D.word z u:=by have h:=D.root_add z 0 u; rw [zero_add] at h; exact h.symm
  have hole:diff v f (D.word t 0)=0:=by change heightParity (D.word t 0+v).val-heightParity (D.word t 0).val=0; rw [add,zero,zero,sub_self]
  have all:=quadratic_two_hole hk hf hi p j ne (diff v f) (FiveFrame.radical_difference_deg ev (D.root u))
      (fun x h=>h.elim (per p mp x) (per j mj x)) (D.word t 0) a b hole (D.word y 0)
  change heightParity (D.word y 0+v).val-heightParity (D.word y 0).val=0 at all; rw [add] at all; exact sub_eq_zero.mp all
end Binary57.Chart
