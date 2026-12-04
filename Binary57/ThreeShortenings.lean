import Binary57.GoodPointSupport
import Binary57.FrameAffine
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem quadratic_three_shortenings (hk:rank C=8) (hf:full C) (hi:Function.Injective (column C))
    (p j k:Fin 57) (pj:p≠j) (pk:p≠k) (jk:j≠k) (f:C→F) (deg:degreeLE 2 f)
    (zero:∀ x:C,x.val p=0 ∨ x.val j=0 ∨ x.val k=0 → f x=0) : ∀ x,f x=0 := by
  by_contra! non; have lower:=minimum_mass 2 f deg non
  have char (a:Fin 57) : ∑ x:C,sign (x.val a)=0 := (char_sum (column C a)).trans (if_neg (hf a))
  have pair (a b:Fin 57) (ne:a≠b) : ∑ x:C,sign (x.val a+x.val b)=0 := by
    have non : column C a+column C b≠0 := by
      intro h; apply ne; apply hi; apply AddMonoidHom.ext; intro x
      exact (by decide : ∀ a b:F,a+b=0 → a=b) _ _ (DFunLike.congr_fun h x)
    exact (char_sum (column C a+column C b)).trans (if_neg non)
  have tri : 0≤∑ x:C,sign (x.val p+x.val j+x.val k) := by
    change 0≤∑ x:C,sign ((column C p+column C j+column C k) x)
    rw [char_sum]; split <;> positivity
  have bit := (by decide : ∀ a b c d:F,(a=0 ∨ b=0 ∨ c=0 → d=0) →
    8*(d.val:ℤ)≤1-sign a-sign b-sign c+sign (a+b)+sign (a+c)+sign (b+c)-sign (a+b+c))
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun (x:C) _=>bit _ _ _ _ (zero x))
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,card8 hk,nsmul_eq_mul,mul_one,char,pair _ _ pj,pair _ _ pk,pair _ _ jk,
    ←Nat.cast_sum] at h
  change 8*(mass f:ℤ)≤_ at h; rw [card8 hk] at lower; omega

theorem descend_at_three (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44) (ub:delta C≠128)
    (three:3≤(nonsing C).card) (y:Word 6) (u:Word 2) :
    heightParity (D.word y u).val=heightParity (D.word y 0).val := by
  let S:=nonsing C
  let e:=Fintype.equivFin S
  let ix (r:Fin 3) : S:=e.symm (Fin.castLE (show 3≤Fintype.card S by simpa only [Fintype.card_coe] using three) r)
  have inj:Function.Injective (fun r=>(ix r).val):=by
    intro i j eq; apply Fin.ext
    exact congrArg (fun t:Fin (Fintype.card S)=>t.val) (e.symm.injective (Subtype.ext eq : ix i=ix j))
  let f:=fun x:C=>heightParity x.val
  let v:=D.word 0 u
  let d:=diff v f
  have van (a:Fin 3) (x:C) (z:x.val (ix a).val=0) : d x=0 := by
    obtain ⟨G,hp⟩:=D.goodPoint_at hk hd ev hf hi top ub _ (ix a).property
    have h:=D.good_root_period G.p G.z G.good (G.coordinate_zero ev) x (hp ▸ z) u
    change heightParity (x+D.word 0 u).val-heightParity x.val=0
    rw [h,sub_self]
  have all:=quadratic_three_shortenings hk hf hi (ix 0).val (ix 1).val (ix 2).val
    (fun h=>(by decide : (0:Fin 3)≠1) (inj h)) (fun h=>(by decide : (0:Fin 3)≠2) (inj h))
    (fun h=>(by decide : (1:Fin 3)≠2) (inj h)) d (FiveFrame.radical_difference_deg ev (D.root u))
    (fun x h=>h.elim (van 0 x) (fun a=>a.elim (van 1 x) (van 2 x)))
  have h:=all (D.word y 0)
  change heightParity (D.word y 0+D.word 0 u).val-heightParity (D.word y 0).val=0 at h
  have w:=D.root_add y 0 u; rw [zero_add] at w
  exact w ▸ sub_eq_zero.mp h
end Binary57.Chart
