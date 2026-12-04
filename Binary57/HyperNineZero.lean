import Binary57.HyperGrid
import Binary57.PlaneLayerBudget
namespace Binary57.Chart.PlaneMap
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} {D:Chart C 6 2} (A:PlaneMap D false)

include A in
theorem nine_needs_mark (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) : (nonsing C).Nonempty := by
  by_contra no
  have k:(nonsing C).card=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp no)
  let P:=singSites C
  have eq:P=selected C := by
    apply Finset.filter_true_of_mem; intro p hp
    apply (Binary60.Low.bitCases _).resolve_right; intro h; exact no ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩⟩
  have g:P=D.group 0:=eq.trans (marked_group D hr)
  have size:P.card=9:=by rw [g]; exact m
  have mk {p} (mp:p∈P) : marked C p := (Finset.mem_filter.mp (eq ▸ mp : p∈selected C)).2
  have q {p} (mp:p∈P) : planeModel false (A.point p)=0 :=
    (A.rep_value hk ev (by omega) p).symm.trans (Finset.mem_filter.mp mp).2
  have each (p) (mp:p∈P) : 1≤A.vs (A.point p) := by
    apply A.vs_lower hk ev (by omega) m _ (q mp)
    let B:=fun i=>stdPair 3 0 (A.point p) (A.point i)
    let U:=P.filter (fun i=>B i=0)
    have self:B p=0:=by rw [show B p=D.quotientPair (A.e (A.point p)) (A.e (A.point p)) from (A.polar ev _ _).symm]; exact alternating ev _
    have erase: U.erase p=P.filter (fun i=>i≠p ∧ B i=0) := by ext i; simp [U]; tauto
    have cap:=A.singular_neighbors hk hd ev hf hi branch p mp
    have ce:=Finset.card_erase_add_one (show p∈U from Finset.mem_filter.mpr ⟨mp,self⟩)
    rw [erase] at ce
    have small:U.card≤4:=by change (P.filter (fun i=>i≠p ∧ B i=0)).card≤3 at cap; omega
    have evp (i) (mi:i∈P) : D.phase i (A.e (A.point p))=B i := by
      have h:=A.evaluate ev i (mk mi) (A.point p) 0
      change (D.word (A.e (A.point p)) 0).val i=B i at h
      simpa only [D.eval,map_zero,add_zero] using h
    have s:=Finset.sum_congr (s₁:=P) rfl (fun i mi=>show (D.phase i (A.e (A.point p))).val+(if B i=0 then 1 else 0)=1 by
      rw [evp i mi]; exact (by decide : ∀ b:F,b.val+(if b=0 then 1 else 0)=1) _)
    rw [Finset.sum_add_distrib,←Finset.card_filter] at s
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at s
    unfold aConst; rw [←g]; change _+U.card=P.card at s; omega
  let I:=P.image A.point
  have ic:I.card=9:=by
    rw [show I.card=P.card from Finset.card_image_of_injOn (fun i mi j mj=>A.point_inj ev hi i j (mk mi) (mk mj)),size]
  have sub:I⊆Finset.univ.erase 0:=by
    intro y h; obtain ⟨p,mp,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_erase.mpr ⟨A.point_nonzero ev hf p (mk mp),Finset.mem_univ _⟩
  have lo:=Finset.sum_le_sum (s:=I) (fun y hy=>show (1:ℤ)≤A.vs y by obtain ⟨p,mp,rfl⟩:=Finset.mem_image.mp hy; exact each p mp)
  have up:=Finset.sum_le_sum_of_subset_of_nonneg (f:=A.vs) sub (fun i hi _=>A.vs_nonneg hd ev _ (Finset.mem_erase.mp hi).1)
  have h:=A.vs_off hk ev (by omega)
  have mass:=(singular_plane hk ev hf hi D hr).2 branch
  rw [k,m] at mass; rw [m] at h; simp only [Finset.sum_const,nsmul_eq_mul,mul_one,ic] at lo; omega
end Binary57.Chart.PlaneMap
