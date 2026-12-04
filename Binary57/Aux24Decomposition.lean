import Binary57.Aux24Selection
import Binary57.HyperbolicSplit4
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2150000

def evaluationPair {n:ℕ} (T:Word 6→ₗ[F] Word n) : DualPair (Word 6) where
  toFun a:= (Binary60.dotLin (T a)).comp T
  map_add' a b:=by apply LinearMap.ext; intro x; change dot (T x) (T (a+b))=dot (T x) (T a)+dot (T x) (T b); rw [map_add,dot_add_right]
  map_smul' c a:=by
    apply LinearMap.ext
    intro x
    change dot (T x) (T (c • a))=c*dot (T x) (T a)
    rw [map_smul]
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem evaluationPair_eq {n:ℕ} (T:Word 6→ₗ[F] Word n) (a b:Word 6):
    evaluationPair T a b=dot (T b) (T a):=rfl

def evaluationRadical {n:ℕ} (T:Word 6→ₗ[F] Word n):Submodule F (Word 6) :=
  (evaluationPair T).ker

theorem mem_evaluationRadical {n:ℕ} (T:Word 6→ₗ[F] Word n) (a:Word 6):
    a∈evaluationRadical T↔∀ b,dot (T a) (T b)=0:=by
  unfold evaluationRadical
  rw [LinearMap.mem_ker]
  constructor
  · intro r b
    have e:=DFunLike.congr_fun r b
    simpa only [evaluationPair_eq,dot_comm (T b),LinearMap.zero_apply] using e
  · intro r
    apply LinearMap.ext
    intro b
    rw [evaluationPair_eq,dot_comm,r,LinearMap.zero_apply]

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem aux24_polar_on_L {n:ℕ} (ev:∀ x:C,2∣wt x.val) (T:Word 6→ₗ[F] Word n)
    (even:∀ x,2∣wt (T x)) (L:Submodule F (Word 6))
    (par:∀ x,halfBit (T x)=D.qBase x+(if x∈L then 0 else 1))
    (a:Word 6) (h:a∈L) (b:Word 6):
    D.quotientPair a b=dot (T a) (T b) :=by
  have he:b+a∈L ↔ b∈L:=by
    constructor
    · intro p
      have t:=L.sub_mem p h
      rwa [add_sub_cancel_right] at t
    · intro p
      exact L.add_mem p h
  let R:=T.range
  have evR (x:R):2∣wt x.val:=by
    obtain ⟨c,e⟩:=x.property
    exact e ▸ even c
  have e:=halfBit_add evR ⟨T b,⟨b,rfl⟩⟩ ⟨T a,⟨a,rfl⟩⟩
  change halfBit (T b+T a)=halfBit (T b)+halfBit (T a)+dot (T b) (T a) at e
  rw [dot_comm (T b) (T a)] at e
  rw [←map_add,par,par b,par a,if_congr he rfl rfl,if_pos h,add_zero,D.base_add ev] at e
  linear_combination e

theorem aux24_pulled_radical {n:ℕ} (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=2) (T:Word 6→ₗ[F] Word n)
    (even:∀ x,2∣wt (T x)) (L:Submodule F (Word 6))
    (par:∀ x,halfBit (T x)=D.qBase x+(if x∈L then 0 else 1)):
    Disjoint (evaluationRadical T) L ∧
      ∀ a∈evaluationRadical T,∀ b∈L,D.quotientPair a b=0:=by
  have zero (a:Word 6) (x:a∈evaluationRadical T) (y:a∈L):a=0:=by
    have pair:D.quotientPair a=0:=by
      apply LinearMap.ext
      intro b
      rw [D.aux24_polar_on_L ev T even L par a y b,(mem_evaluationRadical T a).mp x b,LinearMap.zero_apply]
    exact D.quotientPair_inj hr (pair.trans (map_zero _).symm)
  refine ⟨?_,fun a aK b bL=>?_⟩
  · rw [Submodule.disjoint_def]
    exact zero
  · rw [show D.quotientPair a b=D.quotientPair b a from dot_comm _ _,
      D.aux24_polar_on_L ev T even L par b bL a,dot_comm,(mem_evaluationRadical T a).mp aK b]

theorem aux24_polar_split {n:ℕ} (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=2) (T:Word 6→ₗ[F] Word n)
    (even:∀ x,2∣wt (T x)) (L:Submodule F (Word 6))
    (par:∀ x,halfBit (T x)=D.qBase x+(if x∈L then 0 else 1))
    (dL:Module.finrank F L=4) (dK:Module.finrank F (evaluationRadical T)=2)
    (zero:∀ x∈evaluationRadical T,halfBit (T x)=0) :
    let E:=evaluationRadical T
    ∃ I:(L×E)≃ₗ[F] Word 6,(∀ l k,I (l,k)=l.val+k.val) ∧
      ∀ l k,D.qBase (I (l,k))=halfBit (T l.val)+if k=0 then 0 else 1:=by
  let K:=evaluationRadical T
  obtain ⟨disj,orth⟩:=D.aux24_pulled_radical ev hr T even L par
  have c:IsCompl L K:=by
    refine ⟨disj.symm,?_⟩
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have t:=Submodule.finrank_sup_add_finrank_inf_eq L K
    rw [disj.symm.eq_bot,finrank_bot,add_zero,dL,dK] at t
    rwa [Module.finrank_fin_fun]
  let I:=Submodule.prodEquivOfIsCompl L K c
  refine ⟨I,fun _ _=>rfl,fun l k=>?_⟩
  change D.qBase (l.val+k.val)=halfBit (T l.val)+if k=0 then 0 else 1
  rw [D.base_add ev,orth k.val k.property l.val l.property,add_zero]
  have ql:D.qBase l.val=halfBit (T l.val):=by
    have e:=par l.val
    rw [if_pos l.property,add_zero] at e
    exact e.symm
  rw [ql]
  congr 1
  by_cases h:k=0
  · rw [h,Submodule.coe_zero,if_pos rfl]
    simp [qBase,halfBit]
  · rw [if_neg h]
    have notin:k.val∉L:=by
      intro l'
      have z: k.val∈K⊓L:=⟨k.property,l'⟩
      rw [disj.eq_bot,Submodule.mem_bot] at z
      exact h (Subtype.ext z)
    have p:=par k.val
    rw [zero _ k.property,if_neg notin] at p
    exact (by decide : ∀ q:F,0=q+1→q=1) _ p

end Binary57.Chart
