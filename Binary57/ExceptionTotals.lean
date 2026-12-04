import Binary57.ExceptionOrbit
import Binary57.ExceptionBlocks
namespace Binary57.Marks.ExceptionPlane
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (A:ExceptionPlane C)
theorem totals (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C) :
    perpMass N A.c ≤12 ∧ perpMass (fun x:C=>(heightParity x.val).val) A.c=32 := by
  have n:=A.cardH hk hf
  have row:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>(A.orbit_data hd ev x).1)
  have f:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>(A.orbit_data hd ev x).2)
  have cap:=A.center_cap
  have centre:(∑ x:A.H,if A.central x then (768:ℤ) else 0)=768*((Finset.univ.filter A.central).card:ℤ) := by
    rw [←Finset.sum_filter]; simp [mul_comm]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,A.quad_sum,Finset.sum_const,
    Finset.card_univ,n,nsmul_eq_mul,centre] at row f
  have lo:=A.energy_lower hk hf
  rw [←A.sum_perp,←A.sum_perp]
  change (∑ x:A.H,A.nsHeight x)≤12 ∧ (∑ x:A.H,A.flag x)=32
  change (∑ x:A.H,A.energy x)=((128:ℕ):ℤ)*40-32*(4*∑ x:A.H,A.nsHeight x)+768*((Finset.univ.filter A.central).card:ℤ) at row
  norm_num at row f
  constructor <;> linarith

theorem on_half (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hr:Module.finrank F (radical C)=0) (e:M ≃ₗ[F] C) : evalHalf e ev A.c=1 := by
  let f (x:C):ℤ:=(heightParity x.val).val
  let v (x:C):ℤ:=(heightParity x.val*dot x.val A.c.val).val
  have pt (x:C): f x=(if dot x.val A.c.val=0 then f x else 0)+v x :=
    (by decide : ∀ a b:F,(a.val:ℤ)=(if b=0 then (a.val:ℤ) else 0)+((a*b).val:ℤ)) _ _
  have eq:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>pt x)
  rw [Finset.sum_add_distrib] at eq
  change (∑ x:C,f x)=perpMass f A.c+(∑ x:C,v x) at eq
  rw [(A.totals hk hd ev hf).2,←Equiv.sum_comp e.toEquiv f,←Equiv.sum_comp e.toEquiv v] at eq
  have m:=support_mod_four hk ev hr e
  have cv : (∑ u:M,v (e u))=(mass (supportEval e A.c):ℤ) := by simp only [mass,v,supportEval,Nat.cast_sum]
  have cf : (∑ u:M,f (e u))=(mass (fun x=>heightParity (e x).val):ℤ) := by simp only [mass,f,Nat.cast_sum]
  change (∑ u:M,f (e u))=32+∑ u:M,v (e u) at eq
  rw [cv,cf] at eq
  change ((mass (supportEval e A.c)/2:ℕ):F)=1
  rw [show (1:F)=((1:ℕ):F) from rfl,ZMod.natCast_eq_natCast_iff]
  change _%2=1%2; omega

theorem marked_c (hr:Module.finrank F (radical C)=0) : A.c∈markedWords C := by
  have mark:A.p∈selected C:=by rw [all_marked hr]; exact Finset.mem_univ _
  have mm:marked C A.p:=(Finset.mem_filter.mp mark).2
  have inj:=LinearMap.ker_eq_bot.mp ((polar_ker C).trans (Submodule.finrank_eq_zero.mp hr))
  have same:rep C A.p=A.c := by
    apply inj; ext x; exact (rep_at mm x).trans (A.represents x).symm
  exact Finset.mem_image.mpr ⟨A.p,Finset.mem_filter.mpr ⟨mark,same ▸ A.q_c⟩,same⟩

theorem near_card (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (k:(nonsing C).card=8) : 4≤(neighbors (markedWords C) A.c).card := by
  have row (x:C) : (if dot x.val A.c.val=0 then L x else 0)=
      (if dot x.val A.c.val=0 then N x else 0)+2*(if dot x.val A.c.val=0 then colMass C (nonsing C) x else 0) := by
    by_cases z:dot x.val A.c.val=0 <;> simp [z,L]
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>row x)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  change perpMass L A.c=perpMass N A.c+2*perpMass (colMass C (nonsing C)) A.c at sum
  have lc:L A.c=2:=by
    rw [L,N,if_pos A.q_c,mark_indicator hi,if_pos (A.marked_c hr)]
    unfold height; rw [show hammingNorm A.c.val=26 from A.cw,A.q_c]; decide
  rw [perp_formula hk ev hf hi ell hr A.c A.q_c,mark_perp ev hi A.c (A.marked_c hr),k,lc] at sum
  have n:=(A.totals hk hd ev hf).1; omega
end Binary57.Marks.ExceptionPlane
