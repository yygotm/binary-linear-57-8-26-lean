import Binary57.NineOnePairBase
import Binary57.NineOnePairSides
import Binary57.NineOneOutsideFourteen
import Binary57.NineOneSplitMoments
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks Binary57.NineOneModes
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option linter.constructorNameAsVariable false

private theorem pair_partition {X:Type*} (P:Finset X) (p:X→F) (W:X→ℤ)
    (t:X→PairTable) (law:∀ x∈P,W x=5+(t x).low+(t x).high-(p x).val)
    (g:ℤ→ℤ) (s:ℤ) :
    (∑ x∈P,if p x=0 then g (W x) else s*g (W x))=
      ksum (P.filter (fun x=>p x=0)) t g 0+s*ksum (P.filter (fun x=>p x=1)) t g 1 := by
  have row (x:X): (if p x=0 then g (W x) else s*g (W x))=
      (if p x=0 then g (W x) else 0)+s*(if p x=1 then g (W x) else 0):=by
    rcases Binary60.Low.bitCases (p x) with e|e <;> simp [e]
  simp only [row,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter]
  have part (a:F) (l:ℕ) (al:a.val=l):
      (∑ x∈P.filter (fun x=>p x=a),g (W x))=ksum (P.filter (fun x=>p x=a)) t g l := by
    unfold ksum
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hp,he⟩:=Finset.mem_filter.mp hx
    rw [law x hp,he,al]
  rw [part 0 0 rfl,part 1 1 rfl]

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)
variable {c:C} {j:Fin 57} (T:RealizedPairs C c j)

namespace RealizedPairs

theorem pair_linear_sum (x:C) (hx:x∈(Binary58.half C j).erase 0):
    ((T.table x).low:ℤ)+(T.table x).high=tval x.val+tval (x+c).val := by
  rw [T.l x hx,T.h x hx]
  exact min_add_max _ _

theorem pair_values (x:C) (hx:x∈(Binary58.half C j).erase 0)
    (g:ℤ→ℤ→ℤ) (sym:∀ a b,g a b=g b a):
    g (T.table x).low (T.table x).high=g (tval x.val) (tval (x+c).val) := by
  rw [T.l x hx,T.h x hx]
  by_cases h:tval x.val≤tval (x+c).val
  · rw [min_eq_left h,max_eq_right h]
  · have h':tval (x+c).val≤tval x.val:=by omega
    rw [min_eq_right h',max_eq_left h',sym]

end RealizedPairs

theorem pair_modes_moments (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (c0:c.val M.G.p=0) (w42:wt c.val=42) (on:c.val j≠0) :
    let P:Finset C:=(Binary58.half C j).erase 0
    let S:=P.filter (fun x:C=>x.val M.G.p=0)
    let U:=P.filter (fun x:C=>x.val M.G.p=1)
    let m3:=ksum S T.table kr3 0
    let n3:=ksum U T.table kr3 1
    let m2:=ksum S T.table kr2 0
    let n2:=ksum U T.table kr2 1
    (0≤364+m3+n3 ∧ (364+m3+n3)%128=0) ∧
      (0≤364+m3-n3 ∧ (364+m3-n3)%128=0) ∧
      (0≤91+m2-n2 ∧ (91+m2-n2)%128=0) := by
  dsimp only
  obtain ⟨A,law⟩:=outside_fourteen ev c w42 M.G.p c0
  obtain ⟨k1,k2,k3⟩:=three_split_moments C hk A M.G.p
  let P:Finset C:=(Binary58.half C j).erase 0
  let S:=P.filter (fun x:C=>x.val M.G.p=0)
  let U:=P.filter (fun x:C=>x.val M.G.p=1)
  let W (x:C):ℤ:=hammingNorm (fun i:Fin 14=>x.val (A i))
  let B (x:C):ℤ:=sign (x.val M.G.p)
  have cadd (x:C):(x+c)+c=x:=by rw [add_assoc,twice_codeword,add_zero]
  have Wlaw (x:C):W x=5+tval x.val+tval (x+c).val-(x.val M.G.p).val:=law x
  have Bsym (x:C):(x+c).val M.G.p=x.val M.G.p:=by
    change x.val M.G.p+c.val M.G.p=x.val M.G.p
    rw [c0,add_zero]
  have Wsym (x:C):W (x+c)=W x:=by
    rw [Wlaw,Wlaw,cadd,Bsym]
    ring
  have W0:W 0=0:=by
    change (hammingNorm (0:Word 14):ℤ)=0
    rw [hammingNorm_zero,Nat.cast_zero]
  have vs (g:ℤ→ℤ) (s:ℤ):
      let f (x:C):ℤ:=if x.val M.G.p=0 then g (W x) else s*g (W x)
      (∑ x:C,f x)=2*(g 0+ksum S T.table g 0+s*ksum U T.table g 1) := by
    dsimp only
    let f (x:C):ℤ:=if x.val M.G.p=0 then g (W x) else s*g (W x)
    have sym (x:C):f (x+c)=f x:=by simp only [f,Wsym,Bsym]
    have z:=split_sum c j on f
    simp only [sym,←two_mul,←Finset.mul_sum] at z
    have cut:=Finset.sum_erase_add (Binary58.half C j) f
      (show (0:C)∈Binary58.half C j by simp [Binary58.half])
    change (∑ x∈P,f x)+f 0=_ at cut
    have f0:f 0=g 0:=by
      change (if (0:F)=0 then g (W 0) else s*g (W 0))=g 0
      rw [if_pos rfl,W0]
    have localLaw (x:C) (hx:x∈P):
        W x=5+(T.table x).low+(T.table x).high-(x.val M.G.p).val := by
      change x∈(Binary58.half C j).erase (0:C) at hx
      have eq:((T.table x).low:ℤ)+(T.table x).high=tval x.val+tval (x+c).val :=
        T.pair_linear_sum x hx
      rw [Wlaw]
      linarith only [eq]
    have part:(∑ x∈P,f x)=ksum S T.table g 0+s*ksum U T.table g 1:=
      pair_partition P (fun x:C=>x.val M.G.p) W T.table localLaw g s
    have extSum: (∑ x∈Binary58.half C j,f x)=
        (∑ x∈P,f x)+f 0:=cut.symm
    change (∑ x:C,f x)=_
    rw [z,extSum,part,f0]
    ring
  have f (s:ℤ) (g:ℤ→ℤ) (e:s=1 ∨ s= -1):
      (∑ x:C,if x.val M.G.p=0 then g (W x) else s*g (W x))=
        ∑ x:C, (if s=1 then g (W x) else g (W x)*B x) := by
    apply Finset.sum_congr rfl
    intro x _
    rcases e with h|h <;> rcases Binary60.Low.bitCases (x.val M.G.p) with b|b <;>
      simp only [h,b,if_pos rfl,if_neg one_ne_zero,B,sign,
        show (-1:ℤ)≠1 by decide,ite_true,ite_false,one_mul,mul_one,neg_one_mul,mul_neg,neg_mul]
  have a:=vs kr3 1
  have b:=vs kr3 (-1)
  have c:=vs kr2 (-1)
  dsimp only at a b c
  rw [f 1 kr3 (Or.inl rfl)] at a
  rw [f (-1) kr3 (Or.inr rfl)] at b
  rw [f (-1) kr2 (Or.inr rfl)] at c
  simp only [if_pos (show (1:ℤ)=1 from rfl),if_neg (by decide : (-1:ℤ)≠1),
    show kr3 0=364 by decide,show kr2 0=91 by decide,ite_true,ite_false] at a b c
  change 0≤(∑ x:C,kr3 (W x)) ∧ 256∣(∑ x:C,kr3 (W x)) at k1
  change 0≤(∑ x:C,kr3 (W x)*B x) ∧ 256∣(∑ x:C,kr3 (W x)*B x) at k2
  change 0≤(∑ x:C,kr2 (W x)*B x) ∧ 256∣(∑ x:C,kr2 (W x)*B x) at k3
  rw [a] at k1
  rw [b] at k2
  rw [c] at k3
  simp only [one_mul,neg_one_mul] at k1 k2 k3
  let a₀:=364+ksum S T.table kr3 0+ksum U T.table kr3 1
  let b₀:=364+ksum S T.table kr3 0-ksum U T.table kr3 1
  let c₀:=91+ksum S T.table kr2 0-ksum U T.table kr2 1
  change (0≤a₀ ∧ a₀%128=0) ∧ (0≤b₀ ∧ b₀%128=0) ∧ (0≤c₀ ∧ c₀%128=0)
  have k1':0≤2*a₀ ∧ 256∣2*a₀:=k1
  have k2':0≤2*b₀ ∧ 256∣2*b₀:=by simpa only [b₀,sub_eq_add_neg] using k2
  have k3':0≤2*c₀ ∧ 256∣2*c₀:=by simpa only [c₀,sub_eq_add_neg] using k3
  have r (u:ℤ) (h:0≤2*u ∧ 256∣2*u):0≤u ∧ u%128=0:=by omega
  exact ⟨r _ k1',r _ k2',r _ k3'⟩

end Binary57.Chart.OneProjection
