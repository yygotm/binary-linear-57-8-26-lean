import Binary57.PeakGraph
namespace Binary57.PeakGraph
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
 

theorem one_triangle {I : Type*} [Fintype I] [DecidableEq I] (three : Fintype.card I=3)
    (bit : Fin 5 → I → F) (one : ∀ j,∑ p,sign (bit j p)= -1)
    (even : ∀ p,∑ j,bit j p=0) :
    ∃ t : Edge,∀ e a b,a≠b → ends e={a,b} →
      (∑ p,sign (bit a p+bit b p))=if inside e t then 3 else -1 := by
  classical
  have zero (j : Fin 5) : (Finset.univ.filter (fun p => bit j p=0)).card=1 := by
    have z := sign_sum_zeros (bit j); rw [one,three] at z; omega
  choose col hcol using (fun j => Finset.card_eq_one.mp (zero j))
  have iff0 (j p) : bit j p=0 ↔ p=col j := by
    have e := Finset.ext_iff.mp (hcol j) p; simpa using e
  let grp (p : I) := Finset.univ.filter (fun j : Fin 5 => col j=p)
  have sizes (p : I) : (grp p).card=1 ∨ (grp p).card=3 ∨ (grp p).card=5 := by
    let y : Word 5 := fun j => bit j p
    have eq : (Finset.univ.filter (fun j => y j=0))=grp p := by
      ext j; simp only [grp,Finset.mem_filter,Finset.mem_univ,true_and]; rw [iff0]; exact eq_comm
    have h := (by decide : ∀ y : Word 5,(∑ j,y j)=0 → let k := (Finset.univ.filter (fun j => y j=0)).card
      k=1 ∨ k=3 ∨ k=5) y (even p)
    simpa only [eq] using h
  have sum : (∑ p,(grp p).card)=5 := by
    simp only [grp,Finset.card_filter]; rw [Finset.sum_comm]; simp
  have big : ∃ p,(grp p).card>1 := by
    by_contra! no
    have h (p) : (grp p).card=1 := by have := sizes p; have := no p; omega
    simp [h,three] at sum
  obtain ⟨p,bp⟩ := big
  have rem := Finset.sum_erase_add Finset.univ (fun i => (grp i).card) (Finset.mem_univ p)
  have count : (Finset.univ.erase p).card=2 := by simp [three]
  have low := Finset.sum_le_sum (s:=Finset.univ.erase p) (fun z _ => show 1≤(grp z).card by have := sizes z; omega)
  simp only [Finset.sum_const,count,nsmul_eq_mul,mul_one] at low
  have pc : (grp p).card=3 := by have := sizes p; omega
  have other (q : I) (ne : q≠p) : (grp q).card=1 := by
    have nn := Finset.single_le_sum (f:=fun k => (grp k).card) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    change (grp q).card≤∑ k∈Finset.univ.erase p,(grp k).card at nn
    have := sizes q; omega
  obtain ⟨t,ht⟩ := triangle_labels (grp p) pc
  refine ⟨t,fun e a b ab ea => ?_⟩
  have same : inside e t=true ↔ col a=col b := by
    rw [edge_inside,ea,ht]
    constructor
    · intro sub
      exact ((Finset.mem_filter.mp (sub (Finset.mem_insert_self _ _))).2).trans
        ((Finset.mem_filter.mp (sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2).symm
    · intro eq
      have yes : col a=p := by
        by_contra ne
        obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (other (col a) ne)
        have ma : a∈grp (col a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
        have mb : b∈grp (col a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm⟩
        simp only [hu,Finset.mem_singleton] at ma mb; exact ab (ma.trans mb.symm)
      intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp_all⟩
  by_cases eq : col a=col b
  · have v (z) : bit a z=bit b z := by
      have h : bit a z=0 ↔ bit b z=0 := by rw [iff0,iff0,eq]
      exact (by decide : ∀ x y : F,(x=0 ↔ y=0) → x=y) _ _ h
    simp only [v,CharTwo.add_self_eq_zero,show sign 0=1 by decide,same.mpr eq,ite_true,Finset.sum_const,Finset.card_univ,three]; decide
  · have n : inside e t=false := Bool.eq_false_of_not_eq_true (fun h => eq (same.mp h))
    have point (z : I) : sign (bit a z+bit b z)=1-2*(if z=col a then 1 else 0)-2*(if z=col b then 1 else 0) := by
      have vv : ¬(bit a z=0 ∧ bit b z=0) :=
        fun h => eq (((iff0 a z).mp h.1).symm.trans ((iff0 b z).mp h.2))
      have e := (by decide : ∀ u v : F,¬(u=0 ∧ v=0) → sign (u+v)=1-2*(if u=0 then 1 else 0)-2*(if v=0 then 1 else 0)) _ _ vv
      simpa only [iff0 a z,iff0 b z] using e
    simp only [point,n,Bool.false_eq_true,ite_false,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp [three]
end Binary57.PeakGraph
