import Binary57.EllipticUnique
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C:BinaryCode 57}
noncomputable def wtIndex (x:C) := (tval x.val).toNat
noncomputable def bucket (C:BinaryCode 57) (i:ℕ) := (Finset.univ.erase (0:C)).filter (fun x=>wtIndex x=i)
noncomputable def A57 (C:BinaryCode 57) (i:ℕ) : ℤ:=(bucket C i).card

theorem index_meaning (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (top:∀ x:C,wt x.val≤44)
    (x:C) (nz:x≠0) : wtIndex x<10 ∧ tval x.val=(wtIndex x:ℤ) ∧ wt x.val=26+2*wtIndex x := by
  have w:=hd _ x.property (fun h=>nz (Subtype.ext h)); change 26≤wt x.val at w
  have p:=weight_t (ev x); change (wt x.val:ℤ)=_ at p; have up:=top x
  unfold wtIndex; omega

theorem bucket_sum (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (top:∀ x:C,wt x.val≤44)
    (f:ℕ→ℤ) : (∑ x∈Finset.univ.erase (0:C),f (wtIndex x))=∑ i∈Finset.range 10,A57 C i*f i := by
  have cov:∀ x∈Finset.univ.erase (0:C),wtIndex x∈Finset.range 10:=fun x hx=>Finset.mem_range.mpr (index_meaning hd ev top x (Finset.mem_erase.mp hx).1).1
  have s:=Finset.sum_fiberwise_of_maps_to' cov f
  simpa only [A57,bucket,Finset.sum_const,nsmul_eq_mul] using s.symm

theorem bucket_congr (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (top:∀ x:C,wt x.val≤44)
    (f:ℕ→ℤ) (g:C→ℤ) (agree:∀ x:C,x≠0 → g x=f (wtIndex x)) :
    (∑ x∈Finset.univ.erase (0:C),g x)=∑ i∈Finset.range 10,A57 C i*f i :=
  (Finset.sum_congr rfl (fun x hx=>agree x (Finset.mem_erase.mp hx).1)).trans (bucket_sum hd ev top f)

def nScalar (i:ℕ):ℤ:=if i%2=0 then (i/2:ℕ) else 0
theorem N_at_index (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (top:∀ x:C,wt x.val≤44)
    (x:C) (nz:x≠0) : N x=nScalar (wtIndex x) := by
  obtain ⟨_,_,wt⟩:=index_meaning hd ev top x nz
  unfold N halfBit height 
  change (if (((hammingNorm x.val/2:ℕ):F)=1) then
    ((hammingNorm x.val:ℤ)-28+2*((((hammingNorm x.val/2:ℕ):F)).val:ℤ))/4 else 0)=_
  change hammingNorm x.val=26+2*wtIndex x at wt
  rw [wt,ZMod.val_natCast]; unfold nScalar
  by_cases q:(((26+2*wtIndex x)/2:ℕ):F)=1
  · rw [if_pos q]; have t:=congrArg ZMod.val q; rw [ZMod.val_natCast,ZMod.val_one] at t
    rw [if_pos (by omega)]; push_cast; omega
  · rw [if_neg q]; have z:(((26+2*wtIndex x)/2:ℕ):F)=0:=(Binary60.Low.bitCases _).resolve_right q
    have t:=congrArg ZMod.val z; rw [ZMod.val_natCast,ZMod.val_zero] at t
    rw [if_neg (by omega)]

theorem bucket_limits (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) :
    A57 C 4≤1 ∧ A57 C 6=0 ∧ A57 C 8=0 := by
  have val {i:ℕ} {x:C} (m:x∈bucket C i):N x=nScalar i:=by
    obtain ⟨mz,e⟩:=Finset.mem_filter.mp m
    exact (N_at_index hd ev top x (Finset.mem_erase.mp mz).1).trans (congrArg _ e)
  have a:(bucket C 4).card≤1:=Finset.card_le_one.mpr (fun x mx y my=>unique_double hk hd ev hf hi ell hr empty x y (val mx) (val my))
  have out (i:ℕ) (bad:2<nScalar i) : bucket C i=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x m; have b:=(small_doubles hk hd ev hf hi ell hr empty).1 x; rw [val m] at b; omega
  simp only [A57,out 6 (by decide),out 8 (by decide),Finset.card_empty,Nat.cast_zero,and_self,and_true]
  exact_mod_cast a
end Binary57.Marks
