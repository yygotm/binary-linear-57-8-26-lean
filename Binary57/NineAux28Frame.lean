import Binary57.NineAux28Quotient
import Binary57.ThreeEdgePath
namespace Binary57.Chart.NineQuotient28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def evenFive : Submodule F (Word 5) := (Binary60.dotLin (fun _=>1)).ker

theorem mem_evenFive (x:Word 5):x∈evenFive ↔ 2∣wt x := by
  rw [←ZMod.natCast_eq_zero_iff (wt x) 2]
  change dot x (1:Word 5)=0 ↔ (wt x:F)=0
  simp only [dot,Pi.one_apply,mul_one,wt,norm_eq_sum,Nat.cast_sum,ZMod.natCast_zmod_val]

theorem even_five_dim : Module.finrank F evenFive=4 := by
  have L:(Binary60.dotLin (fun _=>1:Word 5))≠0:=by
    intro h
    have t:=DFunLike.congr_fun h (unit 5 0)
    exact (by decide : Binary60.dotLin (fun _=>1:Word 5) (unit 5 0)≠0) t
  have a:=Module.Dual.finrank_ker_add_one_of_ne_zero L
  rw [Module.finrank_fin_fun] at a
  change Module.finrank F evenFive+1=5 at a
  omega

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 5} (H:NineQuotient28 D T)

theorem onto_even_five (ev:∀ x,2∣wt (T.eval x)):
    ∃ E:Word 4≃ₗ[F] evenFive,∀ w,(E w).val=T.eval (H.E (0,w)) := by
  let P:Word 4→ₗ[F] Word 5:=T.eval.comp (H.E.toLinearMap.comp
    (LinearMap.inr F (Word 2) (Word 4)))
  let Q:Word 4→ₗ[F] evenFive:=P.codRestrict evenFive (fun w=>(mem_evenFive _).mpr (ev (H.E (0,w))))
  have qi:Function.Injective Q:=by
    intro x y h
    apply H.quotient_injective
    have z:=congrArg Subtype.val h
    change P x=P y at z
    exact z
  have range:Module.finrank F Q.range=Module.finrank F evenFive:=by
    rw [LinearMap.finrank_range_of_inj qi,Module.finrank_fin_fun,even_five_dim]
  have sur:Function.Surjective Q:=LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq range)
  exact ⟨LinearEquiv.ofBijective Q ⟨qi,sur⟩,fun _=>rfl⟩

def highFive : Finset (Word 5) := Finset.univ.filter (fun x=>wt x=4)
theorem high_five_card : highFive.card=5 := by decide +kernel

def ellipticFrame : Finset (Word 4):=
  Finset.univ.filter (fun x=>x≠0 ∧ ell4 x=0)
theorem elliptic_frame_card : ellipticFrame.card=5 := by decide +kernel

theorem elliptic_frame_sum : ∑ x∈ellipticFrame,x=0 := by decide +kernel

private theorem hyper_lifts_card (q:F):(∑ k:Word 2,if hyper k+q=0 then (1:ℤ) else 0)=
    1+2*(if q=0 then 1 else 0) :=
  (by decide +kernel : ∀ q:F,(∑ k:Word 2,if hyper k+q=0 then (1:ℤ) else 0)=
    1+2*(if q=0 then 1 else 0)) q

theorem exactly_two_frame_fours (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 4 x)
    (par:∀ x,2∣wt (T.eval x)) (hf:full C) (m:D.nConst=9)
    (E:Word 4≃ₗ[F] evenFive) (eval:∀ w,(E w).val=T.eval (H.E (0,w))) :
    (ellipticFrame.filter (fun w=>wt (E w).val=4)).card=2 := by
  let J:Finset (Word 4):=Finset.univ.filter (fun w=>wt (E w).val=4)
  have ij:Function.Injective (fun w:Word 4=>(E w).val):=fun x y e=>E.injective (Subtype.ext e)
  have n:J.card=5:=by
    have f:J.image (fun w:Word 4=>(E w).val)=highFive:=by
      ext x
      simp only [J,highFive,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨w,h,rfl⟩
        exact h
      · intro h
        have pe:x∈evenFive:=(mem_evenFive _).mpr (by rw [h]; decide)
        obtain ⟨w,eq⟩:=E.surjective ⟨x,pe⟩
        have e:(E w).val=x:=congrArg Subtype.val eq
        exact ⟨w,e.symm ▸ h,e⟩
    have ne:=high_five_card
    rwa [←f,Finset.card_image_of_injective _ ij] at ne
  have tot:(∑ x:Word 6,D.planeMarkMass x)=9:=by
    unfold planeMarkMass
    rw [Finset.sum_comm (s:=Finset.univ) (t:=D.group 0)]
    have rot (i:Fin 57):(∑ x:Word 6,atom (D.frequency i) x)=1:=atom_sum _
    simp only [rot,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast m
  have sum:=Equiv.sum_comp H.E.toEquiv D.planeMarkMass
  rw [Fintype.sum_prod_type,tot] at sum
  change (∑ k:Word 2,∑ w:Word 4,D.planeMarkMass (H.E (k,w)))=9 at sum
  rw [Finset.sum_comm] at sum
  have axis (w:Word 4):
      (∑ k:Word 2,D.planeMarkMass (H.E (k,w)))=
        if wt (E w).val=4 then 1+2*(if ell4 w=0 then 1 else 0) else 0 := by
    simp only [H.mark_description hk ev br hi hr empty Q law par hf,←eval]
    by_cases wt:wt (E w).val=4
    · simpa only [wt,eq_self,true_and,ite_true] using hyper_lifts_card (ell4 w)
    · simp only [wt,false_and,ite_false,Finset.sum_const_zero]
  simp only [axis,←Finset.sum_filter] at sum
  change (∑ w∈J,(1+2*(if ell4 w=0 then (1:ℤ) else 0)))=9 at sum
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,n] at sum
  have eq:J.filter (fun w=>ell4 w=0)=ellipticFrame.filter (fun w=>wt (E w).val=4):=by
    ext w
    simp only [J,ellipticFrame,Finset.mem_filter,Finset.mem_univ,true_and]
    have h:wt (E w).val=4→w≠0:=by
      intro w4 zero
      rw [zero,map_zero,Submodule.coe_zero,show wt (0:Word 5)=0 by decide] at w4
      omega
    tauto
  have result:((J.filter fun w=>ell4 w=0).card:ℤ)=2:=by omega
  rw [eq] at result
  exact_mod_cast result

end Binary57.Chart.NineQuotient28
