import Binary57.ExcessEvaluation
import Binary57.EllipticKernelBound
import Binary57.CostResidual
namespace Binary57.TenComplement
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def one : Word 10:=fun _=>1
def addOne (T:Word 6→ₗ[F] Word 10): (Word 6×F)→ₗ[F] Word 10 :=
  T.coprod ((LinearMap.id : F→ₗ[F] F).smulRight one)

theorem addOne_apply (T:Word 6→ₗ[F] Word 10) (x:Word 6) (b:F):addOne T (x,b)=T x+b • one:=rfl

theorem addOne_inj (T:Word 6→ₗ[F] Word 10) (inj:Function.Injective T)
    (cap:∀ x,wt (T x)≤8): Function.Injective (addOne T) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,b⟩ e
  rw [addOne_apply] at e
  have e':T x=b • one:=(add_eq_zero_iff_eq _ _).mp e
  rcases Binary60.Low.bitCases b with rfl|rfl
  · have z:T x=0:=by simpa only [zero_smul] using e'
    exact Prod.ext (inj (z.trans (map_zero T).symm)) rfl
  · rw [one_smul] at e'
    have h:=cap x
    rw [e',show wt one=10 by decide] at h
    omega

theorem range_dim (T:Word 6→ₗ[F] Word 10) (hinj:Function.Injective (addOne T)):
    Module.finrank F (addOne T).range=7 := by
  rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self]

def parity : Word 10→ₗ[F] F := ∑ i:Fin 10,LinearMap.proj i
theorem parity_app (x:Word 10): parity x=(wt x:F) := by
  rw [wt,norm_eq_sum,Nat.cast_sum]
  simp only [parity,LinearMap.sum_apply,LinearMap.proj_apply,ZMod.natCast_zmod_val]

theorem parity_on_range (T:Word 6→ₗ[F] Word 10) (ev:∀ x,2∣wt (T x)):
    (addOne T).range≤parity.ker := by
  intro y hy
  obtain ⟨⟨x,b⟩,rfl⟩:=hy
  rw [LinearMap.mem_ker,addOne_apply,map_add,map_smul,parity_app (T x),parity_app one,
    (ZMod.natCast_eq_zero_iff _ 2).mpr (ev x),show wt one=10 by decide]
  exact (by decide : ∀ b:F,0+b • (10:F)=0) b

theorem adjunction (T:Word 6→ₗ[F] Word 10)
    (inj:Function.Injective T) (cap:∀ x,wt (T x)≤8) (ev:∀ x,2∣wt (T x)) :
    ∃ (Q:Word 10→ₗ[F] Word 3) (l:Word 3→ₗ[F] F),
      Q.ker=(addOne T).range ∧ l.comp Q=parity ∧ l≠0 := by
  let R:=(addOne T).range
  have p:Module.finrank F R=7:=range_dim T (addOne_inj T inj cap)
  have h:=R.finrank_quotient_add_finrank
  rw [p,Module.finrank_fin_fun] at h
  have dim:Module.finrank F ((Word 10) ⧸ R)=3:=by omega
  let J:((Word 10) ⧸ R)≃ₗ[F] Word 3 :=
    (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (dim.trans (Module.finrank_fin_fun F).symm)).some
  let Q:=J.toLinearMap.comp R.mkQ
  let l:Word 3→ₗ[F] F:=(R.liftQ parity (parity_on_range T ev)).comp J.symm.toLinearMap
  have L:l.comp Q=parity:=by
    apply LinearMap.ext
    intro x
    change R.liftQ parity (parity_on_range T ev) (J.symm (J (R.mkQ x)))=parity x
    rw [J.symm_apply_apply]
    exact R.liftQ_apply parity x
  have ker:Q.ker=R:=by unfold Q; simp [LinearMap.ker_comp]
  refine ⟨Q,l,ker,L,?_⟩
  intro z
  rw [z,LinearMap.zero_comp] at L
  have t:=DFunLike.congr_fun L (Pi.single (0:Fin 10) (1:F))
  change 0=parity (Pi.single (0:Fin 10) (1:F)) at t
  have q:parity (Pi.single (0:Fin 10) (1:F))=1:=by decide
  exact zero_ne_one (t.trans q)

end Binary57.TenComplement
