import Binary57.SixAuxBlockChart
import Binary57.SixAuxNoSix
import Binary57.HyperbolicSplit4
import Binary57.WittQuotientLift
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1850000

variable {C:BinaryCode 57} (D:Chart C 6 2)

structure SixRankFourNonsing (T:ExcessEvaluation D 6) where
  E:(Word 2×Word 4)≃ₗ[F] Word 6
  Q:Word 4≃ₗ[F] (Plane×Plane)
  form:∀ k l,D.qBase (E (k,l))=hyper k+ell4 l
  site:∀ k l,wt (T.eval (E (k,l)))=wt (ExcessEvaluation.block33 (Q l))
  atS:E (1,0)=D.markSum

theorem six_rank_four_nonsing (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (T:ExcessEvaluation D 6) (Q:Word 6→F) (rank:Module.finrank F T.eval.range=4)
    (par:∀ x,2∣wt (T.eval x)) (ns:D.markSum≠0) (s:D.qBase D.markSum=1)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 6 x):
    Nonempty (SixRankFourNonsing D T) :=by
  let K:=T.eval.ker
  have ksum:D.markSum∈K:=D.aux28_kernel_contains_sum T Q hk ev br hi hr empty ns s (by decide) law
  have kd:Module.finrank F K=2:=by
    have b:=T.eval.finrank_range_add_finrank_ker
    rw [rank,Module.finrank_fin_fun] at b
    change 4+Module.finrank F K=6 at b
    omega
  let s0:K:=⟨D.markSum,ksum⟩
  obtain ⟨a,an,asum⟩:∃ a:K,a≠0 ∧ a≠s0:=by
    by_contra! h
    have incl:(Finset.univ:Finset K)⊆{0,s0}:=by
      intro x _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (h x)
    have cnt:=Finset.card_le_card incl
    have hi':({0,s0}:Finset K).card≤2:=(Finset.card_insert_le _ _).trans (by simp)
    have c:Fintype.card K=4:=by rw [Module.card_eq_pow_finrank (K:=F),kd]; decide
    rw [Finset.card_univ,c] at cnt
    omega
  let b:=a+s0
  have bnot:b≠s0:=fun j=>an (add_right_cancel (j.trans (zero_add s0).symm))
  have az:a.val≠0:=fun z=>an (Subtype.ext z)
  have bz:b.val≠0:=by
    intro z
    apply asum
    apply Subtype.ext
    exact (add_eq_zero_iff_eq _ _).mp z
  have q0 (x:K) (ne:x.val≠0) (ns:x≠s0):D.qBase x.val=0:=
    (D.aux28_kernel_sign T Q hk ev br hi hr empty law x ne).resolve_right
      (fun f=>ns (Subtype.ext f.1))
  have aq:=q0 a az asum
  have bq:=q0 b bz bnot
  have ab:a.val+b.val=D.markSum:=by
    change a.val+(a.val+D.markSum)=D.markSum
    rw [←add_assoc,show a.val+a.val=0 by funext j; exact CharTwo.add_self_eq_zero _,zero_add]
  have one:D.quotientPair a.val b.val=1:=by
    have r:=D.base_add_symm ev a.val b.val
    rw [ab,s,aq,bq,zero_add,zero_add] at r
    exact r.symm
  obtain ⟨E,Ea,Eb,q⟩:=D.hyperbolic_split4 hk ev br hr a.val b.val aq bq one
  have eS:E (1,0)=D.markSum:=by
    rw [show ((1:Word 2),(0:Word 4))=(unit 2 0,0)+(unit 2 1,0) by decide,map_add,Ea,Eb,ab]
  obtain ⟨P,p,sur,ker,lay⟩:=T.block33_chart hr rank par
  have ea:P (E (unit 2 0,0))=0:=by rw [Ea,←LinearMap.mem_ker,ker]; exact a.property
  have eb:P (E (unit 2 1,0))=0:=by rw [Eb,←LinearMap.mem_ker,ker]; exact b.property
  have plain (k:Word 2):P (E (k,0))=0:=by
    have e:k=k 0 • unit 2 0+k 1 • unit 2 1:=(decompose k).symm.trans (by rw [Fin.sum_univ_two])
    rw [show (k,(0:Word 4))=k 0 • (unit 2 0,(0:Word 4))+k 1 • (unit 2 1,(0:Word 4)) by
      exact Prod.ext e (by simp),map_add,map_add,map_smul,map_smul,map_smul,map_smul,ea,eb,smul_zero,smul_zero,add_zero]
  have strip (k:Word 2) (l:Word 4):P (E (k,l))=P (E (0,l)):=by
    rw [show (k,l)=(k,0)+(0,l) by simp,map_add,map_add,plain,zero_add]
  let A:Word 4→ₗ[F] (Plane×Plane):=P.comp (E.toLinearMap.comp (LinearMap.inr F (Word 2) (Word 4)))
  have A_sur:Function.Surjective A:=by
    intro x
    obtain ⟨y,r⟩:=sur x
    obtain ⟨⟨k,l⟩,rfl⟩:=E.surjective y
    exact ⟨l,(strip k l).symm.trans r⟩
  have A_bij:Function.Bijective A:=(Fintype.bijective_iff_surjective_and_card _).mpr ⟨A_sur,by decide⟩
  refine ⟨⟨E,LinearEquiv.ofBijective A A_bij,q,fun k l=>?_,eS⟩⟩
  have e:=congrArg wt (lay (E (k,l)))
  rw [ExcessEvaluation.coordinate_permute_wt,strip] at e
  exact e

end Binary57.Chart
