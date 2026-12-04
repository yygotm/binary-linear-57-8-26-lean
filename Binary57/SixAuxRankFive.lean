import Binary57.SixAuxNoSix
import Binary57.HyperbolicSplit4
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2050000

def evenSix : Submodule F (Word 6) := (Binary60.dotLin (1:Word 6)).ker

theorem evenSix_finrank : Module.finrank F evenSix=5 :=by
  have r:Function.Surjective (Binary60.dotLin (1:Word 6)):=by
    intro x
    exact ⟨x • unit 6 0,by rw [map_smul]; simp [Binary60.dotLin,dot,unit,Pi.single_apply]⟩
  have e:=(Binary60.dotLin (1:Word 6)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr r,finrank_top,Module.finrank_self,Module.finrank_fin_fun] at e
  change 1+Module.finrank F evenSix=6 at e
  omega

theorem mem_evenSix (x:Word 6): x∈evenSix↔2∣wt x:=by
  unfold evenSix
  rw [LinearMap.mem_ker]
  change dot x 1=0↔2∣wt x
  have e:(wt x:F)=dot x (1:Word 6):=by
    simp only [wt,norm_eq_sum,Nat.cast_sum,dot,mul_one,Pi.one_apply,ZMod.natCast_zmod_val]
  rw [←e,ZMod.natCast_eq_zero_iff]

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem six_eval_range (T:ExcessEvaluation D 6) (rank:Module.finrank F T.eval.range=5)
    (even:∀ x,2∣wt (T.eval x)):T.eval.range=evenSix :=by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    exact (mem_evenSix _).mpr (even x)
  · rw [rank,evenSix_finrank]

theorem six_eval_kernel (T:ExcessEvaluation D 6) (rank:Module.finrank F T.eval.range=5):
    ∃ z:Word 6,z≠0 ∧ ∀ x,x∈T.eval.ker ↔ x=0 ∨ x=z :=by
  have rr:=T.eval.finrank_range_add_finrank_ker
  rw [rank,Module.finrank_fin_fun] at rr
  have d:Module.finrank F T.eval.ker=1:=by omega
  let J: F≃ₗ[F] T.eval.ker:=LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self,d])
  let z:=J 1
  have nz:z.val≠0:=fun h=>one_ne_zero (J.map_eq_zero_iff.mp (Subtype.ext h))
  refine ⟨z.val,nz,fun x=>⟨?_,?_⟩⟩
  · intro h
    obtain ⟨a,q⟩:=J.surjective ⟨x,h⟩
    rcases Binary60.Low.bitCases a with a0|a1
    · rw [a0,map_zero] at q
      exact Or.inl (congrArg Subtype.val q.symm)
    · rw [a1] at q
      exact Or.inr (congrArg Subtype.val q.symm)
  · rintro (rfl|rfl)
    · exact T.eval.ker.zero_mem
    · exact z.property

structure SixOddRankFive (T:ExcessEvaluation D 6) where
  z:Word 6
  z_ne:z≠0
  z0:D.qBase z=0
  ker:∀ x,x∈T.eval.ker ↔ x=0 ∨ x=z
  sum_image:T.eval D.markSum=1
  pair:D.quotientPair z D.markSum=1
  coordinates:(Word 2×Word 4)≃ₗ[F] Word 6
  point_z:coordinates (unit 2 0,0)=z
  point_s:coordinates (unit 2 0+unit 2 1,0)=D.markSum
  form:∀ p w,D.qBase (coordinates (p,w))=hyper p+ell4 w

theorem odd_six_rank_five (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (T:ExcessEvaluation D 6)
    (Q:Word 6→F) (h:ℕ) (s:D.qBase D.markSum=1) (ns:D.markSum≠0)
    (eps1:eps h=1) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x):
    Nonempty (SixOddRankFive D T) :=by
  obtain ⟨z,nz,ker⟩:=D.six_eval_kernel T dim
  have fz:z∈T.eval.ker:=(ker z).mpr (Or.inr rfl)
  have zq:D.qBase z=0:= (D.aux28_kernel_sign T Q hk ev br hi hr empty law ⟨z,fz⟩ nz).resolve_right
    (fun a=>by have e:=a.2; rw [eps1] at e; norm_num at e)
  have y:=law D.markSum ns
  rw [s,ZMod.val_one,signedMarks,D.mark_singular hk ev br hi hr empty _ s,zero_add,atom,
    if_pos rfl,eps1,one_mul] at y
  have cap:wt (T.eval D.markSum)≤6:=(Finset.card_filter_le _ _).trans (by decide)
  have image:T.eval D.markSum=1:=(by decide +kernel : ∀ u:Word 6,wt u=6→u=1) _ (by omega)
  have neq:D.markSum≠z:=by
    intro eq
    rw [eq,zq] at s
    exact zero_ne_one s
  have sx:D.markSum+z≠0:=fun h=>neq ((add_eq_zero_iff_eq _ _).mp h)
  have sz:D.markSum+z≠D.markSum:=fun h=>nz (add_left_cancel (h.trans (add_zero _).symm))
  have six:wt (T.eval (D.markSum+z))=6:=by
    rw [map_add,LinearMap.mem_ker.mp fz,add_zero,image]
    decide
  have mark: D.signedMarks h (D.markSum+z)=1:=
    (D.aux28_signed_by_weight T Q hk ev br hi hr empty law _ sx sz).2.2 six
  have zero:D.qBase (D.markSum+z)=0:=(Binary60.Low.bitCases _).resolve_right (by
    intro bad
    rw [signedMarks,D.mark_singular hk ev br hi hr empty _ bad,atom,if_neg sz,mul_zero,add_zero] at mark
    omega)
  have pair:D.quotientPair z D.markSum=1:=by
    have k:=D.base_add ev D.markSum z
    rw [zero,s,zq,add_zero] at k
    exact (by decide : ∀ a:F,0=1+a→a=1) _ k
  have pr:D.quotientPair z (D.markSum+z)=1:=by
    rw [map_add,pair,show D.quotientPair z z=0 from alternating ev (D.word z 0),
      add_zero]
  obtain ⟨E,a,b,e⟩:=D.hyperbolic_split4 hk ev br hr z (D.markSum+z) zq zero pr
  have sum:E (unit 2 0+unit 2 1,0)=D.markSum:=by
    rw [show (unit 2 0+unit 2 1,(0:Word 4))=(unit 2 0,0)+(unit 2 1,0) by simp,map_add,a,b]
    have zz:z+z=0:=by funext i; exact CharTwo.add_self_eq_zero _
    rw [add_comm D.markSum z,←add_assoc,zz,zero_add]
  exact ⟨⟨z,nz,zq,ker,image,pair,E,a,sum,e⟩⟩

end Binary57.Chart
