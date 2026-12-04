import Binary57.EllipticGoodMass
import Binary57.GraphCount
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
variable {C:BinaryCode 57}
noncomputable def markedWords (C:BinaryCode 57) := (nonsing C).image (rep C)

theorem mark_indicator (hi:Function.Injective (column C)) (x:C) :
    colMass C (nonsing C) x=if x∈markedWords C then 1 else 0 := by
  have inj : Set.InjOn (rep C) (nonsing C:Finset _) := by
    intro p mp j mj eq; exact rep_inj hi (Finset.mem_filter.mp (Finset.mem_filter.mp mp).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp mj).1).2 eq
  have h := Finset.sum_image (f:=fun y:C=>if y=x then (1:ℤ) else 0) (s:=nonsing C) (g:=rep C) inj
  change _=(if x∈(nonsing C).image (rep C) then 1 else 0)
  unfold colMass; rw [←h]; simp

theorem mark_perp (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (c:C) (m:c∈markedWords C) :
    perpMass (colMass C (nonsing C)) c=((neighbors (markedWords C) c).card:ℤ)+1 := by
  let P:=markedWords C
  let H:=P.filter (fun x=>dot c.val x.val=0)
  have mc : c∈H := Finset.mem_filter.mpr ⟨m,Symplectic.alternating ev _⟩
  have eq:H.erase c=neighbors P c := by ext x; simp [H,neighbors,and_assoc,and_left_comm,and_comm]
  have card:=Finset.card_erase_add_one mc; rw [eq] at card
  have row (x:C) : (if dot x.val c.val=0 then colMass C (nonsing C) x else 0)=(if x∈H then (1:ℤ) else 0) := by
    rw [mark_indicator hi,dot_comm x.val]; by_cases a:x∈P <;> by_cases b:dot c.val x.val=0 <;> simp [H,P] at a ⊢ <;> simp_all [P]
  unfold perpMass; simp_rw [row]; simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact_mod_cast card.symm

theorem all_good_mem {c:C} (m:c∈goods C) : c∈markedWords C := by
  obtain ⟨p,h,rfl⟩:=Finset.mem_image.mp m; exact Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp h).1,rfl⟩

theorem good_L (hi:Function.Injective (column C)) (c:C) (m:c∈goods C) : L c=3 ∨ L c=5 := by
  obtain ⟨q,p,r,g⟩:=in_goods m
  rw [L,N,if_pos q,mark_indicator hi,if_pos (all_good_mem m)]
  unfold height; change halfBit c.val=1 at q
  rcases g.1 with w|w <;> rw [show hammingNorm c.val=_ from w,q] <;> decide

 
theorem good_degree_formula (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (c:C) (m:c∈goods C) :
    8+2*(1+((neighbors (markedWords C) c).card:ℤ))≤14+2*(nonsing C).card-4*L c := by
  have row (x:C) : (if dot x.val c.val=0 then L x else 0)=
      (if dot x.val c.val=0 then N x else 0)+2*(if dot x.val c.val=0 then colMass C (nonsing C) x else 0) := by
    by_cases z:dot x.val c.val=0 <;> simp [z,L]
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>row x)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  change perpMass L c=perpMass N c+2*perpMass (colMass C (nonsing C)) c at sum
  have good:=in_goods m
  rw [perp_formula hk ev hf hi ell hr c good.1,mark_perp ev hi c (all_good_mem m)] at sum
  have lower:=good_perp_mass hk hd ev hr c good; omega

theorem good_degree_cap (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (c:C) (m:c∈goods C) : (neighbors (markedWords C) c).card+4≤(nonsing C).card := by
  have f:=good_degree_formula hk hd ev hf hi ell hr c m
  rcases good_L hi c m with h|h <;> omega
end Binary57.Marks
