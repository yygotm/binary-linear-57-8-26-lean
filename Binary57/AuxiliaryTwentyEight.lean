import Binary57.ThirtySixGeometry
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (addDeg constDeg)
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem cut_twenty_eight (hr:Module.finrank F (radical C)=2) (g:Word 6→F) (dg:degreeLE 2 g)
    (mg:mass g=28) (p:Word 6) (np:p≠0):D.multEval (fun x=>((g x).val:ℤ)) p=12 ∨ D.multEval (fun x=>((g x).val:ℤ)) p=16:=by
  let t:=fun x=>g x+1
  have deg:degreeLE 2 t:=addDeg 2 dg (constDeg 2 1)
  have complement (x:Word 6):(t x).val+(g x).val=1:=(by decide : ∀ a:F,(a+1).val+a.val=1) _
  have total:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>complement x)
  rw [Finset.sum_add_distrib] at total
  have count:mass t=36:=by
    change mass t+mass g=∑ _x:Word 6,(1:ℕ) at total; simp only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul,mul_one] at total; omega
  have old:=D.eval_thirtysix hr t deg count p np
  have all:=D.mult_eval_bits (fun _=>1) p
  simp only [FT,one_mul,D.plane_orthogonal hr,if_neg np,Finset.sum_const,Finset.card_univ,show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul,mul_one] at all
  have r (x:Word 6):((t x).val:ℤ)*((D.quotientPair x p).val:ℤ)+((g x).val:ℤ)*((D.quotientPair x p).val:ℤ)=1*((D.quotientPair x p).val:ℤ):=by
    rw [←add_mul]; exact congrArg (·*((D.quotientPair x p).val:ℤ)) (by exact_mod_cast complement x)
  have c:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>r x); rw [Finset.sum_add_distrib] at c
  change D.multEval (fun x=>((t x).val:ℤ)) p+D.multEval (fun x=>((g x).val:ℤ)) p=D.multEval (fun _=>1) p at c; omega

 
theorem excess_eq21 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (hf:full C) (h:ℕ) (m:D.nConst=2*h+1) (hs:D.markSum≠0) (mg:mass (D.auxG h)=28) (p:Word 6) (np:p≠0):
    ∃ b:F,D.multEval D.excess p=2*((D.qBase p).val:ℤ)+2*b.val+4*D.signedMarks h p := by
  have z:=D.aux_eval19 hk ev br hr hf h m hs p np
  rw [D.eval_decomposition hk ev br hr h m p] at z
  rcases D.cut_twenty_eight hr _ (D.aux_quadratic ev h) mg p np with e|e
  · refine ⟨1,?_⟩; rw [e] at z; change _=2*((D.qBase p).val:ℤ)+2*1+_; omega
  · refine ⟨0,?_⟩; rw [e] at z; change _=2*((D.qBase p).val:ℤ)+2*0+_; omega

theorem kernel_twenty_eight (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (empty:nonsing C=∅) (h:ℕ) (m:D.nConst=2*h+1) (hs:D.markSum≠0) (mg:mass (D.auxG h)=28)
    (p:Word 6) (q:D.qBase p=1): D.multEval D.excess p=0 ↔ p=D.markSum ∧ h%2=0 := by
  have nz:p≠0:=by intro z; rw [z] at q; simp [qBase,halfBit] at q
  obtain ⟨b,e⟩:=D.excess_eq21 hk ev br hr hf h m hs mg p nz
  have z:=D.mark_singular hk ev br hi hr empty p q
  rw [q,show ((1:F).val:ℤ)=1 from rfl,signedMarks,z,zero_add] at e
  have nn:0≤D.multEval D.excess p:=(D.eval_bounds D.excess (fun x=>by change 0≤D.auxD x/2;have l:=D.aux_nonnegative hd ev x;omega) p).1
  have scalar (P Q:Prop) [Decidable P] [Decidable Q] (v:ℤ) (nn:0≤v) (b:F) (eq:v=2*1+2*(b.val:ℤ)+4*((if Q then (-1:ℤ) else 1)*(if P then 1 else 0))):v=0 ↔ P ∧ Q:=by
    subst v; by_cases a:P <;> by_cases c:Q <;> rcases Binary60.Low.bitCases b with rfl|rfl <;> simp only [a,c,ite_true,ite_false,show ((1:F).val:ℤ)=1 from rfl,show ((0:F).val:ℤ)=0 from rfl] at nn ⊢ <;> first | (norm_num at nn; done) | norm_num
  exact scalar _ _ _ nn b e
end Binary57.Chart
