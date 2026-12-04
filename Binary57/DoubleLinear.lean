import Binary57.DoubleFamily
import Binary57.DoubleCensus
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 450000
variable {C : BinaryCode 57} {D : Chart C 4 4} {A : FiveFrame D} {v : Fin 5 → V} {d : V}
variable (G : A.Family v d)

theorem Family.component (a : V) (hit : ∃ z,dot a (G.L z)≠0) :
    4≤(if dot a G.R.l≠0 then 1 else 0)+(activeLayers G.N).card := by
  let f (z : V) := dot a (G.L z)
  obtain ⟨z,n⟩ := hit
  have deg := G.quadratic a
  have four := Symplectic.card_four (supp f) ⟨z,mem_supp.mpr n⟩ (support_even deg (by decide)) (support_sum deg (by decide))
  let p (z : V) : Nat := if f z≠0 then 1 else 0
  have count : (supp f).card=∑ z,p z := by rw [Binary60.Low.supp,Finset.card_filter]
  have frame (i : Fin 5) : p (A.pt i).val=0 := by simp [p,f,(G.frame i).1,dot]
  have ns (u : edges D) : p u.val≤(if (G.N u).l≠0 then 1 else 0) := by
    by_cases e : (G.N u).l=0
    · simp only [G.Nl] at e; simp [p,f,e,G.Nl,dot]
    · simp only [if_pos e]; dsimp only [p]; split <;> decide
  rw [count,A.split_fibres,←Finset.sum_coe_sort (edges D) p] at four
  simp only [frame,Finset.sum_const_zero,add_zero] at four
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => ns u)
  have cnt : (activeLayers G.N).card=∑ y,if (G.N y).l≠0 then 1 else 0 := Finset.card_filter _ _
  rw [←cnt] at b
  change (∑ u : edges D,p u.val)≤(activeLayers G.N).card at b
  change 4≤(if dot a (G.L 0)≠0 then 1 else 0)+_ at four
  rw [G.Rl]; omega

theorem detects : ∀ b : V,b≠0 → ∃ a : V,dot a b≠0 := by decide +kernel
theorem separates : ∀ b c : V,b≠0 → b≠c → ∃ a : V,dot a b≠0 ∧ dot a c=0 := by decide +kernel

theorem Family.linear_three (nz : G.R.l≠0) : 3≤(activeLayers G.N).card := by
  obtain ⟨a,h⟩ := detects _ nz
  have e := G.component a ⟨0,G.Rl ▸ h⟩
  rw [if_pos h] at e; omega

theorem Family.linear_four (ne : d≠0) (l : G.R.l=0) (c : G.R.c=0) : 4≤(activeLayers G.N).card := by
  have e := A.split_fibres G.c
  rw [←G.Rc,c,←Finset.sum_coe_sort (edges D) G.c] at e
  simp only [fun i => (G.frame i).2,Finset.sum_const_zero,zero_add,G.odd] at e
  have some : ∃ u : edges D,(G.N u).c≠0 := by
    by_contra! no
    have z (u : edges D) : G.c u.val=0 := (G.Nc u).symm.trans (no u)
    simp [z] at e
  obtain ⟨u,n⟩ := some
  have nz : (G.N u).l≠0 := by
    rcases (G.N u).width_cases ne with h|h|h|h
    · exact (n h.2.2).elim
    · exact h.2.1
    · exact fun eq => h.2 (by simp [eq,dot])
    · exact h.2.1
  obtain ⟨a,h⟩ := detects _ nz
  have low := G.component a ⟨u.val,by rwa [←G.Nl]⟩
  simpa [l,dot] using low

theorem Family.equal_three (ct : (activeLayers G.N).card=3) (u : edges D) (nz : (G.N u).l≠0) :
    (G.N u).l=G.R.l := by
  by_contra no
  obtain ⟨a,one,zero⟩ := separates _ _ nz no
  have e := G.component a ⟨u.val,by rwa [←G.Nl]⟩
  simp [zero,ct] at e
end Binary57.FiveFrame
