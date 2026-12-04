import Binary57.ThirteenFivePlane
import Binary57.NineAux28Model
import Binary57.WittDuals

namespace Binary57.ThirteenFive
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EightOdd WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

def planeVector : Fin 4→Word 8:=![maskP,bits8 51,bits8 83,bits8 139]
def encodePlane : Word 4→ₗ[F] Word 8 where
  toFun x:=∑ i:Fin 4,x i • planeVector i
  map_add' x y:=by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x:=by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem encode_plane_inj : Function.Injective encodePlane:=by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  exact (by decide +kernel : ∀ x:Word 4,encodePlane x=0→x=0)

theorem plane_range (x:Word 8):x∈encodePlane.range↔planeShape x:=
  (by decide +kernel : ∀ x:Word 8,(∃ y:Word 4,encodePlane y=x)↔planeShape x) x

variable {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 8) (L:Submodule F (Word 6))

theorem lift_coordinates (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=2) (dim:Module.finrank F L=4) (ns:D.markSum≠0)
    (p:Equiv.Perm (Fin 8))
    (even:∀ x,2∣wt (T.eval x)) (s0:T.eval D.markSum=0)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (A:Word 6→ₗ[F] Word 8) (agree:A=(Cost.permute p).toLinearMap.comp T.eval)
    (all:∀ x:Word 8,x∈A.range↔fiveSpace x)
    (plane:∀ x:Word 8,x∈(A.comp L.subtype).range↔planeShape x):
    ∃ (R:Word 4≃ₗ[F] L) (E:(Word 2×Word 4)≃ₗ[F] Word 6),
      (∀ x,A (R x).val=encodePlane x) ∧ (∀ x,E (0,x)=(R x).val) ∧
      E (unit 2 0,0)=D.markSum ∧
      (∀ k x,A (E (k,x))=encodePlane x+k 1 • maskW) ∧
      (∀ k x,E (k,x)∈L↔k=0) ∧
      (∀ k x,D.qBase (E (k,x))=halfBit (encodePlane x)+(if k=0 then 0 else 1)):=by
  let U:=evaluationRadical T.eval
  obtain ⟨disj,orth⟩:=D.aux24_pulled_radical ev hr T.eval even L par
  have sU:D.markSum∈U:=(mem_evaluationRadical _ _).mpr (fun y=>by rw [s0,dot]; simp)
  obtain ⟨r,wr⟩:=(all maskW).mpr (by decide)
  have Ar (x:Word 6):A x=Cost.permute p (T.eval x):=by rw [agree]; rfl
  have rU:r∈U:=by
    apply (mem_evaluationRadical _ _).mpr
    intro x
    have w:=((five_radical maskW (by decide)).mpr (Or.inr rfl)) (A x) ((all _).mp ⟨x,rfl⟩)
    rw [←wr,Ar,Ar,permute_dot] at w
    exact w
  have sk (k:Word 2):pairSpan D.markSum r k∈U:=
    U.add_mem (U.smul_mem _ sU) (U.smul_mem _ rU)
  have wa (k:Word 2):A (pairSpan D.markSum r k)= k 1 • maskW:=by
    change A (k 0 • D.markSum+k 1 • r)=_
    rw [map_add,map_smul,map_smul,wr,Ar D.markSum,s0,map_zero,smul_zero,zero_add]
  have injPair:Function.Injective (pairSpan D.markSum r):=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro k h
    have p1:k 1=0:=by
      have q:=wa k
      rw [h,map_zero] at q
      exact (Binary60.Low.bitCases _).resolve_right (by intro z; rw [z,one_smul] at q; exact (by decide : (0:Word 8)≠maskW) q)
    have p0:k 0=0:=by
      change k 0 • D.markSum+k 1 • r=0 at h
      rw [p1,zero_smul,add_zero] at h
      exact (Binary60.Low.bitCases _).resolve_right (by intro z; rw [z,one_smul] at h; exact ns h)
    funext i
    fin_cases i
    · exact p0
    · exact p1
  let G:Word 2×L→ₗ[F] Word 6:=(pairSpan D.markSum r).coprod L.subtype
  have gLaw (k:Word 2) (x:L):G (k,x)=pairSpan D.markSum r k+x.val:=rfl
  have gi:Function.Injective G:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨k,x⟩ h
    rw [gLaw] at h
    have t:= (add_eq_zero_iff_eq _ _).mp h
    have z:x.val=0:=Submodule.disjoint_def.mp disj _ (t ▸ sk k) x.property
    have zk:k=0:=injPair ((t.trans z).trans (map_zero _).symm)
    exact Prod.ext zk (Subtype.ext z)
  have gs:Function.Surjective G:=LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
    rw [LinearMap.finrank_range_of_inj gi,Module.finrank_prod,dim,Module.finrank_fin_fun,Module.finrank_fin_fun]))
  let W:=LinearEquiv.ofBijective G ⟨gi,gs⟩
  let B:=A.comp L.subtype
  have bi:Function.Injective B:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y h
    have z:T.eval y.val=0:=(Cost.permute p).map_eq_zero_iff.mp ((Ar y.val).symm.trans h)
    have u:y.val∈U:=(mem_evaluationRadical _ _).mpr (fun q=>by rw [z,dot]; simp)
    exact Subtype.ext (Submodule.disjoint_def.mp disj _ u y.property)
  have eqB:encodePlane.range=B.range:=by ext x; exact (plane_range x).trans (plane x).symm
  let R:Word 4≃ₗ[F] L:=(LinearEquiv.ofInjective encodePlane encode_plane_inj).trans
    ((LinearEquiv.ofEq _ _ eqB).trans (LinearEquiv.ofInjective B bi).symm)
  have rv (x:Word 4):A (R x).val=encodePlane x:=by
    let J:=LinearEquiv.ofInjective B bi
    change (J (J.symm ((LinearEquiv.ofEq _ _ eqB) (LinearEquiv.ofInjective encodePlane encode_plane_inj x)))).val=_
    rw [J.apply_symm_apply]
    rfl
  let E:=((LinearEquiv.refl F (Word 2)).prodCongr R).trans W
  have ep (k:Word 2) (x:Word 4):E (k,x)=pairSpan D.markSum r k+(R x).val:=rfl
  have inL (k:Word 2) (x:Word 4):E (k,x)∈L↔k=0:=by
    constructor
    · intro m
      have kL:pairSpan D.markSum r k∈L:=by
        have t:=L.sub_mem m (R x).property
        rwa [ep,add_sub_cancel_right] at t
      exact injPair ((Submodule.disjoint_def.mp disj _ (sk _) kL).trans (map_zero _).symm)
    · intro e
      rw [ep,e,map_zero,zero_add]
      exact (R x).property
  refine ⟨R,E,rv,fun x=>by rw [ep,map_zero,zero_add],?_,fun k x=>?_,inL,fun k x=>?_⟩
  · rw [ep,map_zero,Submodule.coe_zero,add_zero]
    change (1:F) • D.markSum+(0:F) • r=D.markSum
    rw [one_smul,zero_smul,add_zero]
  · rw [ep,map_add,wa,rv,add_comm]
  · have lv:D.qBase (R x).val=halfBit (encodePlane x):=by
      have e:=par (R x).val
      rw [if_pos (R x).property,add_zero] at e
      apply e.symm.trans
      rw [←rv,Ar]
      exact congrArg (fun n:ℕ=>((n/2:ℕ):F)) (permute_weight p _).symm
    have qk:D.qBase (pairSpan D.markSum r k)=if k=0 then 0 else 1:=by
      have hw:halfBit (T.eval (pairSpan D.markSum r k))=0:=by
        change ((wt (T.eval (pairSpan D.markSum r k))/2:ℕ):F)=0
        have v:wt (T.eval (pairSpan D.markSum r k))=wt (k 1 • maskW):=by
          rw [←wa,Ar,permute_weight]
        rw [v]
        exact (by decide : ∀ a:F,((wt (a • maskW)/2:ℕ):F)=0) (k 1)
      have lp:pairSpan D.markSum r k∈L↔k=0:=by
        simpa only [ep,map_zero,Submodule.coe_zero,add_zero] using inL k 0
      have pq:=par (pairSpan D.markSum r k)
      rw [hw,if_congr lp rfl rfl] at pq
      exact (by decide : ∀ a b:F,0=a+b→a=b) _ _ pq
    have eq : D.quotientPair (R x).val (pairSpan D.markSum r k)=0 :=
      (dot_comm _ _).trans (orth _ (sk k) _ (R x).property)
    rw [ep,D.base_add ev,eq,add_zero,lv,qk,add_comm]

end Binary57.ThirteenFive
