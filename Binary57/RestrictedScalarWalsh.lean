import Binary57.ScalarDual
import Binary57.FrameAffine
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem restricted_signal (hi:Function.Injective (column C)) (E:Word 5 →ₗ[F] Word 6)
    (inj:Function.Injective E) (l:Word 2→+F) (z:Word 5→+F) :
    0≤∑ x:Word 5,D.signedGroup l (E x)*sign (z x) ∧
    (∑ x:Word 5,D.signedGroup l (E x)*sign (z x))≤64 := by
  let S := (D.group l).filter (fun i=>(D.phase i).comp E.toAddMonoidHom=z)
  have phase (i:Fin 57) : (∑ x:Word 5,sign (D.phase i (E x))*sign (z x)) =
      if (D.phase i).comp E.toAddMonoidHom=z then 32 else 0 := by
    simpa only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
      show (Fintype.card (Word 5):ℤ)=32 by decide] using
      (char_pair ((D.phase i).comp E.toAddMonoidHom) z)
  have eq : (∑ x:Word 5,D.signedGroup l (E x)*sign (z x))=32*(S.card:ℤ) := by
    simp only [signedGroup,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [phase,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,S]
    ring
  let R := LinearMap.range E
  have dR : Module.finrank F R=5 := by rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]
  have dQ : Module.finrank F ((Word 6) ⧸ R)=1 := by
    have h:=R.finrank_quotient_add_finrank; rw [dR,Module.finrank_fin_fun] at h; omega
  have rt : R≠⊤:=by intro h; rw [h,finrank_top,Module.finrank_fin_fun] at dR; omega
  obtain ⟨y,ny⟩:=SetLike.exists_of_lt (lt_top_iff_ne_top.mpr rt)
  let f : S→F := fun i=>D.phase i.val y
  have full : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply D.phase_inj hi l (Finset.mem_filter.mp i.property).1 (Finset.mem_filter.mp j.property).1
    apply AddMonoidHom.ext
    intro x
    have k (r:Word 6) (mr:r∈R):D.phase i.val r=D.phase j.val r := by
      obtain ⟨a,rfl⟩:=mr
      exact (DFunLike.congr_fun (Finset.mem_filter.mp i.property).2 a).trans
        (DFunLike.congr_fun (Finset.mem_filter.mp j.property).2 a).symm
    have non : R.mkQ y ≠ 0 := fun a=>ny.2 (by simpa only [←LinearMap.mem_ker,Submodule.ker_mkQ] using a)
    have sp : Submodule.span F {R.mkQ y}=⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton non,dQ])
    have mx : R.mkQ x ∈ Submodule.span F {R.mkQ y} := by rw [sp]; trivial
    obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp mx
    have hx:x-b • y∈R := by
      rw [←Submodule.ker_mkQ R,LinearMap.mem_ker]
      rw [map_sub,map_smul,hb,sub_self]
    have u:=k _ hx
    rcases Binary60.Low.bitCases b with rfl|rfl
    · simpa using u
    · simp only [one_smul,map_sub] at u
      change D.phase i.val y=D.phase j.val y at h
      rw [h] at u; exact sub_left_inj.mp u
  have le:=Fintype.card_le_of_injective f full
  rw [Fintype.card_coe,show Fintype.card F=2 by decide] at le
  rw [eq]; omega
end Binary57.Chart
