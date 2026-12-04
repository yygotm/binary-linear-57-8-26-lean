import Binary57.MarkedAt
import Binary57.FiveAbstractGraph
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

noncomputable def fiveSpan : Word 5→ₗ[F] Word 6 := ∑ i,(LinearMap.proj i).smulRight (D.markedAt m i)
theorem fiveSpan_pair (hr:Module.finrank F (radical C)=2) (u:Word 5) (y:Word 6) :
    D.quotientPair (D.fiveSpan m u) y=dot u (D.siteEval m y) := by
  simp only [fiveSpan,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,D.markedAt_eval m hr,smul_eq_mul,dot]

theorem five_span_kernel (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (hr:Module.finrank F (radical C)=2) (even:∀ x,2∣D.aConst x) (u:Word 5) :
    D.fiveSpan m u=0 → u=0 ∨ u=(fun _=>1) := by
  intro z
  obtain ⟨range,_⟩:=D.five_even_image hk hd ev ub m even
  have all (i j:Fin 5):u i=u j:=by
    by_cases a:i=j
    · rw [a]
    let w:=Isotropic.unit 5 i+Isotropic.unit 5 j
    have h:w∈(D.siteEval m).range:=by
      rw [range,LinearMap.mem_ker,evenFunctional_weight]
      have wt2 : wt w=2 := (by decide : ∀ i j:Fin 5,i≠j → wt (Isotropic.unit 5 i+Isotropic.unit 5 j)=2) i j a
      rw [wt2]; decide
    obtain ⟨y,hy⟩:=h
    have q:=D.fiveSpan_pair m hr u y
    rw [z,map_zero,LinearMap.zero_apply,hy] at q
    have ax (i:Fin 5):dot u (Isotropic.unit 5 i)=u i:=by simp [dot,Isotropic.unit,Pi.single_apply,mul_ite]
    unfold w at q; rw [dot_add_right,ax,ax] at q
    exact (by decide : ∀ a b:F,0=a+b→a=b) (u i) (u j) q
  rcases Binary60.Low.bitCases (u 0) with h|h
  · exact Or.inl (funext fun i=>(all i 0).trans h)
  · exact Or.inr (funext fun i=>(all i 0).trans h)

theorem five_span_sum_zero (hr:Module.finrank F (radical C)=2) (even:∀ x,2∣D.aConst x) :
    ∑ i:Fin 5,D.markedAt m i=0 := by
  rw [D.markedAt_sum m]
  apply D.quotientPair_inj hr
  apply LinearMap.ext; intro y
  have b:((D.aConst y:ℕ):F)=0:=(ZMod.natCast_eq_zero_iff _ 2).mpr (even y)
  rw [map_zero,LinearMap.zero_apply]
  exact (D.eval_parity hr y).symm.trans b

theorem five_gram_kernel (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (hr:Module.finrank F (radical C)=2) (even:∀ x,2∣D.aConst x)
    (u:Word 5) (h:∀ i,D.quotientPair (D.markedAt m i) (D.fiveSpan m u)=0) :
    u=0 ∨ u=(fun _=>1) := by
  let x:=D.fiveSpan m u
  have hT:D.siteEval m x=0:=funext (fun i=>(D.markedAt_eval m hr i x).trans (h i))
  have hx:x∈D.constantMap.ker:=D.site_kernel m ▸ (hT : x∈(D.siteEval m).ker)
  let R:=D.constantMap.ker
  let y:R:=⟨x,hx⟩
  have z : Symplectic.restrictPair D.quotientPair R y=0 := by
    apply LinearMap.ext; intro a
    change D.quotientPair x a.val=0
    have ma:a.val∈(D.siteEval m).ker:=(D.site_kernel m).symm ▸ a.property
    have k:D.siteEval m a.val=0:=ma
    rw [D.fiveSpan_pair m hr u a.val,k]; simp [dot]
  have zero : y=0 := (D.kernel_two_nondegenerate hk hd ev ub m even) (z.trans (map_zero _).symm)
  exact D.five_span_kernel m hk hd ev ub hr even u (congrArg (fun t:R=>t.val) zero)
end Binary57.Chart
