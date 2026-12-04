import Binary57.ThirtyResidual
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192

theorem pair_at_mark {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (top : ∀ x:C,wt x.val≤44) (p : Fin 57) (c:C) (represents : ∀ x:C,dot x.val c.val=x.val p)
    (ns : halfBit c.val=1) :
    (wt c.val=26 ∧ ∃ e d:C,wt e.val=44 ∧ wt d.val=42 ∧ e+d=c ∧ e.val p=0 ∧ d.val p=0) ∨
    ((wt c.val=30 ∨ wt c.val=38) ∧ ∀ x:C,x.val p=0 → heightParity (x+c).val=heightParity x.val) := by
  rcases selected_shortening hk hd ev hf hi p c represents ns (top c) with ⟨cw,t,tc,k,eff,ds,par⟩|good
  · left; refine ⟨cw,?_⟩
    obtain ⟨y,hy⟩ := Thirty.effective_all_one k ds par eff
    obtain ⟨x,hx⟩ := y.property
    let a : C := ⟨x.val,(hyper_member.mp x.property).1⟩
    let b := a+c
    have e := projected_pair t x
    change wt x.val+wt (x.val+t.val)=wt t.val+2*wt (puncture t.val (hyper C p) x) at e
    rw [hx,hy] at e
    rw [tc,cw] at e
    change wt a.val+wt b.val=_ at e
    have ca := top a; have cb := top b; have ea := ev a
    have sum : a+b=c := by apply Subtype.ext; funext i; exact (by decide : ∀ u v:F,u+(u+v)=v) _ _
    have za : a.val p=0 := (hyper_member.mp x.property).2
    have zc : c.val p=0 := tc ▸ (hyper_member.mp t.property).2
    have zb : b.val p=0 := by change a.val p+c.val p=0; rw [za,zc,add_zero]
    rcases (show (wt a.val=44 ∧ wt b.val=42) ∨ (wt b.val=44 ∧ wt a.val=42) by omega) with q|q
    · exact ⟨a,b,q.1,q.2,sum,za,zb⟩
    · exact ⟨b,a,q.1,q.2,(add_comm b a).trans sum,zb,za⟩
  · exact Or.inr good

theorem joint_zeros {n} (e d : Word n) :
    2*(Finset.univ.filter (fun i => e i=0 ∧ d i=0)).card+wt e+wt d+wt (e+d)=2*n := by
  simp only [Finset.card_filter,Finset.mul_sum,wt,norm_eq_sum,←Finset.sum_add_distrib]
  have row (i : Fin n) : 2*(if e i=0 ∧ d i=0 then 1 else 0)+(e i).val+(d i).val+((e+d) i).val=2 :=
    (by decide : ∀ a b:F,2*(if a=0 ∧ b=0 then 1 else 0)+a.val+b.val+(a+b).val=2) _ _
  simp_rw [row]; simp [Nat.mul_comm]

theorem single_zero {C : BinaryCode 57} {e d c:C} {p : Fin 57}
    (a : wt e.val=44) (b : wt d.val=42) (w : wt c.val=26) (sum : e+d=c)
    (ze:e.val p=0) (zd:d.val p=0) :
    ∀ i,e.val i=0 → d.val i=0 → i=p := by
  let S := Finset.univ.filter (fun i => e.val i=0 ∧ d.val i=0)
  have h := joint_zeros e.val d.val
  change 2*S.card+wt e.val+wt d.val+wt (e+d).val=_ at h
  rw [sum,w,a,b] at h
  have one : S.card≤1 := by omega
  intro i u v
  have mi : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,v⟩
  have mp : p∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ze,zd⟩
  exact Finset.card_le_one.mp one i mi p mp

end Binary57.Marks
