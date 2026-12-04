import Binary57.FiveFrameQuadratic
import Binary57.FiveRankFourClose
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks FiveRankFour ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

def formPoint (i:Fin 5):Word 6 := FiveRankFour.point (#[1,2,4,8,15][i.val]!)
include m in
theorem five_rank_four_mass (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (even:∀ y,2∣D.aConst y) :
    Nonempty (MassModel D FiveRankFour.v) := by
  obtain ⟨j,e,n2,gram⟩:=D.five_gram_even_model m hk hd ev (by omega) hr empty even
  obtain ⟨_,four⟩:=D.five_even_image hk hd ev (by omega) m even
  have dim:Module.finrank F D.constantMap.ker=2:=by
    rw [Module.card_eq_pow_finrank (K:=F),show Fintype.card F=2 by decide] at four
    exact Nat.pow_right_injective (by decide : 1<2) (four.trans (by decide : 4=2^2))
  obtain ⟨J⟩ : Nonempty (Word 2≃ₗ[F] D.constantMap.ker) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun,dim])
  let T:=D.frameEncode m e J
  have inj:=D.frameEncode_inj m hk hd ev (by omega) hr even e J
  let E:Word 6≃ₗ[F] Word 6:=LinearEquiv.ofBijective T ⟨inj,LinearMap.surjective_of_injective inj⟩
  let c:=decide (j=0)
  have tag:j=(if c then 0 else 1):=by fin_cases j <;> simp_all [c]
  rw [tag] at gram
  have model (x:Word 6):D.qBase (E x)=modelQ c x:=D.encoded_q m hk hd ev (by omega) hr empty c e J gram x
  have nc:c=false:=by
    cases q:c
    · rfl
    · have gauss:=D.sign_plane hk ev (by omega)
      rw [←Equiv.sum_comp E.toEquiv (fun x=>sign (D.qBase x))] at gauss
      change 4*(∑ x:Word 6,sign (D.qBase (E x)))=_ at gauss
      simp only [model,q,complete_sum,br] at gauss
      omega
  have Q (x:Word 6):D.qBase (E x)=FiveRankFour.q x:=by rw [model,nc]; rfl
  have B (a b:Word 6):D.quotientPair (E a) (E b)=FiveRankFour.pair a b := by
    have z:=Q (a+b)
    rw [map_add,D.base_add_symm ev,Q,Q] at z
    exact (by decide : ∀ p q b a:F,p+q+b=a→b=a+p+q) _ _ _ _ z
  have front (i:Fin 4):E (formPoint i.castSucc)=D.markedAt m (e i.castSucc) := by
    rw [show formPoint i.castSucc=Isotropic.unit 6 (i.castAdd 2) from
      (by decide : ∀ j:Fin 4,formPoint j.castSucc=Isotropic.unit 6 (j.castAdd 2)) i]
    exact D.frame_image_front m e J i
  have points (i:Fin 5):E (formPoint i)=D.markedAt m (e i) := by
    refine Fin.lastCases ?_ front i
    have Z:(∑ j:Fin 5,D.markedAt m (e j))=0:=
      (Equiv.sum_comp e (D.markedAt m)).trans (D.five_span_sum_zero m hr even)
    rw [Fin.sum_univ_castSucc] at Z
    have z:(∑ j:Fin 4,D.markedAt m (e j.castSucc))=D.markedAt m (e (Fin.last 4)):=(add_eq_zero_iff_eq _ _).mp Z
    rw [←z]
    have eq:(∑ i:Fin 4,formPoint i.castSucc)=formPoint (Fin.last 4):=by decide +kernel
    rw [←eq,map_sum]
    exact Finset.sum_congr rfl (fun j _=>front j)
  have W (x:Word 6):D.aConst (E x)=∑ i:Fin 5,(FiveRankFour.pair (formPoint i) x).val := by
    have h:=D.site_weight m (E x)
    rw [wt,norm_eq_sum,←Equiv.sum_comp e (fun i=>(D.siteEval m (E x) i).val)] at h
    have t (i:Fin 5):(D.siteEval m (E x) (e i)).val=(FiveRankFour.pair (formPoint i) x).val := by
      rw [D.markedAt_eval m hr,←points,B]
    simp only [t] at h; exact h.symm
  refine ⟨⟨E,fun x nx=>?_⟩⟩
  have h:=D.heights_plane hk ev (by omega) (E x)
  rw [W,Q,m] at h
  unfold FiveRankFour.v
  rw [if_neg nx]
  change 2*D.layerMass (E x)=_ at h
  simp only [formPoint,Nat.cast_sum] at h
  omega

theorem no_five_rank_four (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (rank_four:¬Function.Surjective (D.siteEval m)) : False := by
  have even:=D.proper_five_even hk hd ev (by omega) m rank_four
  obtain ⟨M⟩:=D.five_rank_four_mass m hk hd ev br hr empty even
  have h:=D.heights_plane hk ev (by omega) 0
  rw [m] at h
  have org:D.layerMass 0= -2:=by
    change 2*D.layerMass 0=_ at h
    rw [show D.qBase 0=0 by simp [qBase,halfBit],show D.aConst 0=0 by simp [aConst]] at h
    norm_num at h; omega
  have freq:=D.five_seven_frequency hk hd ev hf hi br hr empty (Or.inl m)
  exact FiveRankFour.no_rank_four_model M hk hd ev hi (by omega) org (freq.1 m)

end Binary57.Chart
