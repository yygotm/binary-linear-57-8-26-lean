import Binary57.HyperbolicSplit4
import Binary57.NineAuxHyperbolic
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

variable {C:BinaryCode 57} (D:Chart C 6 2)

structure NineQuotient28 (T:ExcessEvaluation D 5) where
  E:(Word 2×Word 4)≃ₗ[F] Word 6
  q:∀ k w,D.qBase (E (k,w))=hyper k+ell4 w
  kernel:∀ k:Word 2,T.eval (E (k,0))=0
  site:∀ k w,T.eval (E (k,w))=T.eval (E (0,w))
  sumAt:D.markSum=E (1,0)
  quotient_injective:Function.Injective (fun w:Word 4=>T.eval (E (0,w)))

theorem nine_aux28_coordinates (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (T:ExcessEvaluation D 5) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 4 x)
    (sn:D.markSum≠0) (q:D.qBase D.markSum=1) (dim:Module.finrank F T.eval.ker=2) :
    Nonempty (NineQuotient28 D T) := by
  obtain ⟨a,b,ha,hb,s,qa,qb,p⟩:=D.nine_aux28_hyperbolic hk ev br hi hr empty T Q law sn q dim
  obtain ⟨E,Ea,Eb,lawE⟩:=D.hyperbolic_split4 hk ev br hr a b qa qb p
  have ea: T.eval (E (unit 2 0,0))=0:=Ea.symm ▸ LinearMap.mem_ker.mp ha
  have eb: T.eval (E (unit 2 1,0))=0:=Eb.symm ▸ LinearMap.mem_ker.mp hb
  have kernel (k:Word 2): T.eval (E (k,0))=0:=by
    have decomp:(k,(0:Word 4))=
        k 0 • (unit 2 0,(0:Word 4))+k 1 • (unit 2 1,(0:Word 4)):=by
      refine Prod.ext ?_ ?_
      · change k=k 0 • unit 2 0+k 1 • unit 2 1
        exact (decompose k).symm.trans (by rw [Fin.sum_univ_two])
      · simp
    rw [decomp,map_add,map_add,map_smul,map_smul,map_smul,map_smul,ea,eb,smul_zero,smul_zero,add_zero]
  have site (k:Word 2) (w:Word 4):
      T.eval (E (k,w))=T.eval (E (0,w)):=by
    rw [show (k,w)=(k,0)+(0,w) by simp,map_add,map_add,kernel,zero_add]
  have sat: D.markSum=E ((1:Word 2),0):=by
    rw [←s,show ((1:Word 2),(0:Word 4))=(unit 2 0,0)+(unit 2 1,0) by decide,
      map_add,Ea,Eb]
  let L:Word 2→ₗ[F] Word 6:=E.toLinearMap.comp (LinearMap.inl F (Word 2) (Word 4))
  have inj:Function.Injective L:=fun x y h=>congrArg Prod.fst (E.injective h)
  have ran:L.range=T.eval.ker:=by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro v ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (kernel x)
    · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun,dim]
  have nz (w:Word 4) (e:T.eval (E (0,w))=0):w=0:=by
    have p:E (0,w)∈T.eval.ker:=LinearMap.mem_ker.mpr e
    rw [←ran] at p
    obtain ⟨k,h⟩:=p
    exact (congrArg Prod.snd (E.injective h)).symm
  have inject:Function.Injective (fun w:Word 4=>T.eval (E (0,w))):=by
    intro x y h
    apply sub_eq_zero.mp
    apply nz
    change T.eval (E (0,x))=T.eval (E (0,y)) at h
    rw [show ((0:Word 2),x-y)=((0:Word 2),x)-((0:Word 2),y) by simp,
      map_sub,map_sub,h,sub_self]
  exact ⟨⟨E,lawE,kernel,site,sat,inject⟩⟩

namespace NineQuotient28
variable {D} {T:ExcessEvaluation D 5} (H:NineQuotient28 D T)

theorem mark_description (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 4 x)
    (par:∀ x,2∣wt (T.eval x)) (hf:full C) (k:Word 2) (w:Word 4) :
    D.planeMarkMass (H.E (k,w))=
      if wt (T.eval (H.E (0,w)))=4 ∧ hyper k+ell4 w=0 then 1 else 0 := by
  by_cases z:(k,w)=0
  · rw [z,map_zero,D.no_origin_mark hr hf]
    have wz:w=0:=congrArg Prod.snd z
    rw [wz,show H.E (0,0)=0 from map_zero H.E,map_zero]
    simp [wt]
  have nz:H.E (k,w)≠0:=H.E.map_ne_zero_iff.mpr z
  by_cases s:H.E (k,w)=D.markSum
  · have t:hyper k+ell4 w=1:=by
      have r:H.E (k,w)=H.E (1,0):=s.trans H.sumAt
      have e:=H.E.injective r
      rw [show k=1 from congrArg Prod.fst e,show w=0 from congrArg Prod.snd e]
      decide
    have q1:D.qBase (H.E (k,w))=1:=(H.q k w).trans t
    rw [D.mark_singular hk ev br hi hr empty _ q1,t]
    simp
  have y:D.signedMarks 4 (H.E (k,w))=D.planeMarkMass (H.E (k,w)):=by
    rw [signedMarks,atom,if_neg s,mul_zero,add_zero]
  have wtmax:wt (T.eval (H.E (k,w)))≤5 := by
    unfold wt hammingNorm
    exact (Finset.card_filter_le _ _).trans (by decide)
  have e:=par (H.E (k,w))
  have cases:wt (T.eval (H.E (k,w)))=0 ∨ wt (T.eval (H.E (k,w)))=2 ∨
      wt (T.eval (H.E (k,w)))=4:=by omega
  have qa: (Q (H.E (k,w))).val≤1:=Nat.le_of_lt_succ (ZMod.val_lt _)
  have qb: (D.qBase (H.E (k,w))).val≤1:=Nat.le_of_lt_succ (ZMod.val_lt _)
  have v:=law _ nz
  rw [y] at v
  rw [←H.site k w,←H.q k w]
  have u:=D.mark_mass_is_bit hi hr (H.E (k,w))
  rcases cases with r|r|r
  · rw [r]
    simp only [show (0:ℕ)≠4 by decide,false_and,ite_false]
    omega
  · rw [r]
    simp only [show (2:ℕ)≠4 by decide,false_and,ite_false]
    omega
  · rw [r]
    rcases Binary60.Low.bitCases (D.qBase (H.E (k,w))) with q|q <;> rw [q] at v ⊢
    · simp only [ZMod.val_zero,Nat.cast_zero] at v
      simp only [eq_self,and_self,ite_true]
      omega
    · simp only [ZMod.val_one,Nat.cast_one] at v
      simp only [one_ne_zero,and_false,ite_false]
      omega

end NineQuotient28
end Binary57.Chart
