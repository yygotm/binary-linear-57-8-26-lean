import Binary57.PlaneCandidates
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {C:BinaryCode 57} {D:Chart C 6 2}
structure GoodPoint (D:Chart C 6 2) where
  p : Fin 57
  z : Word 6
  rep : ∀ x:C,dot x.val (D.word z 0).val=x.val p
  one : D.qBase z=1
  good : ∀ u,Good p (D.word z u)

theorem goodPoint_at (D:Chart C 6 2) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44)
    (ub:delta C≠128) (p:Fin 57) (m:p∈nonsing C) : ∃ G:GoodPoint D,G.p=p := by
  have a:=Finset.mem_filter.mp m
  have marked:=(Finset.mem_filter.mp a.1).2
  obtain ⟨⟨z,v⟩,h⟩:=D.coords.surjective (Marks.rep C p)
  change D.word z v=Marks.rep C p at h
  have one : D.qBase z=1 := by rw [←D.q_descends hk ev ub z v,h]; exact a.2
  have rep' (x:C) : dot x.val (D.word z 0).val=x.val p := by
    have f:=rep_at marked x; rw [←h] at f
    have e:=D.root_add z 0 v; rw [zero_add] at e
    rw [e,Submodule.coe_add,dot_add_right,show dot x.val (D.word 0 v).val=0 from D.root v x,add_zero] at f; exact f
  exact ⟨⟨p,z,rep',one,D.nonsingular_fibre_good hk hd ev hf hi top ub p z rep' one⟩,rfl⟩

theorem a_le (D:Chart C 6 2) (z:Word 6) : D.aConst z≤D.nConst := by
  have h:=Finset.sum_le_sum (s:=D.group 0) (fun i _ => show (D.phase i z).val≤1 by have :=ZMod.val_lt (D.phase i z); omega)
  simpa only [aConst,nConst,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using h

theorem a_triangle (D:Chart C 6 2) (y z:Word 6) : D.aConst y+D.aConst (y+z)+D.aConst z≤2*D.nConst := by
  have bit := (by decide : ∀ a b:F,a.val+(a+b).val+b.val≤2)
  have h:=Finset.sum_le_sum (s:=D.group 0) (fun i _=>bit (D.phase i y) (D.phase i z))
  simpa only [aConst,nConst,map_add,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm 2] using h

namespace GoodPoint
variable (G:GoodPoint D)
theorem coordinate_zero (ev:∀ x:C,2∣wt x.val) : (D.word G.z 0).val G.p=0 :=
  (G.rep _).symm.trans (Symplectic.alternating ev _)

theorem a_cases (size:D.nConst=5 ∨ D.nConst=9) :
    (D.nConst=5 → D.aConst G.z=4) ∧ (D.nConst=9 → D.aConst G.z=6 ∨ D.aConst G.z=8) := by
  let t:=fun u:Word 2=>(wt (D.word G.z u).val:ℤ)
  have all (u:Word 2) : t u=30 ∨ t u=38 := by rcases (G.good u).1 with z|z <;> unfold t <;> rw [z] <;> decide
  have a:=all 0; have b:=all r01; have c:=all r10; have d:=all r11
  have e:=D.weights_plane G.z
  change (∑ u:Word 2,t u)=_ at e; rw [sum_four] at e
  have bound:=D.a_le G.z
  constructor <;> intro m <;> omega

theorem zero_at (ev:∀ x:C,2∣wt x.val) (y:Word 6) (u:Word 2) :
    (D.word y u).val G.p=D.quotientPair G.z y := by
  rw [←G.rep]; exact Symplectic.quotient_dot D y G.z u 0

theorem add_word (y z:Word 6) (u v:Word 2) :
    D.word (y+z) (u+v)=D.word y u+D.word z v := (D.coords.map_add (y,u) (z,v)).symm.symm

theorem f_constant (ev:∀ x:C,2∣wt x.val) (y:Word 6) (hy:D.quotientPair G.z y=0) (u:Word 2) :
    heightParity (D.word y u).val=heightParity (D.word y 0).val := by
  have p:=D.good_root_period G.p G.z G.good (G.coordinate_zero ev) (D.word y 0) ((G.zero_at ev y 0).trans hy) u
  have w:=D.root_add y 0 u; rw [zero_add] at w; rwa [←w] at p

theorem coset_period (ev:∀ x:C,2∣wt x.val) (y:Word 6) (hy:D.quotientPair G.z y=0) (u:Word 2) :
    heightParity (D.word (y+G.z) u).val=heightParity (D.word y 0).val := by
  have p:=(G.good u).2 (D.word y 0) ((G.zero_at ev y 0).trans hy)
  have w:=add_word (D:=D) y G.z 0 u; rw [zero_add] at w; rwa [←w] at p

end GoodPoint
end Binary57.Chart
