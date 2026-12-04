import Binary57.SixOddFrameCount
import Binary57.NineAux28Canonical
import Binary57.FiveFramePentagon
namespace Binary57.Chart.OddSixCoordinates
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation NineQuotient28 SevenEval
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

def tailFive : Word 6→ₗ[F] Word 5 :=
  LinearMap.pi (fun i=>LinearMap.proj i.succ)

def padSix : Word 5→ₗ[F] Word 6 where
  toFun x:=Fin.cons 0 x
  map_add' a b:=by
    funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [Pi.add_apply]
  map_smul' c a:=by
    funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [Pi.smul_apply,smul_eq_mul]

def padTail : Word 4→ₗ[F] Word 6:=padSix.comp E5

theorem padTail_inj : Function.Injective padTail :=by decide +kernel

theorem padTail_equiv : ∃ P:Word 4≃ₗ[F] oddCuts false,∀ w,(P w).val=padTail w:=by
  let e:=padTail.codRestrict (oddCuts false)
    (by decide +kernel : ∀ w:Word 4,padTail w∈oddCuts false)
  have inj:Function.Injective e:=fun a b h=>padTail_inj (congrArg Subtype.val h)
  have dim:Module.finrank F e.range=Module.finrank F (oddCuts false):=by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun,odd_cuts_dim]
  exact ⟨LinearEquiv.ofBijective e ⟨inj,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq dim)⟩,fun _=>rfl⟩

theorem tail_inj : ∀ a b:Word 6,a∈oddCuts false→b∈oddCuts false→tailFive a=tailFive b→a=b :=
  by decide +kernel
theorem tail_weight : ∀ a:Word 6,a∈oddCuts false→wt (tailFive a)=wt a:=by decide +kernel

theorem pad_rename_wt (e:Equiv.Perm (Fin 5)) (w:Word 4) (j:F):
    wt (padTail (relabelEven e w)+j • (1:Word 6))=wt (padTail w+j • (1:Word 6)) :=by
  simp only [wt,norm_eq_sum]
  rw [Fin.sum_univ_succ (fun i:Fin 6=>((padTail (relabelEven e w)+j • (1:Word 6)) i).val),
    Fin.sum_univ_succ (fun i:Fin 6=>((padTail w+j • (1:Word 6)) i).val)]
  have rule (w:Word 4) (k:Fin 5):
      (padTail w+j • (1:Word 6)) k.succ=E5 w k+j :=by
    change E5 w k+j*1=E5 w k+j
    rw [mul_one]
  have zero (w:Word 4):(padTail w+j • (1:Word 6)) 0=j:=by
    change 0+j*1=j
    rw [zero_add,mul_one]
  simp only [zero,rule,show ∀ i:Fin 5,E5 (relabelEven e w) i=E5 w (e.symm i) from rotate_rule e w]
  rw [Equiv.sum_comp e.symm (fun i=>(E5 w i+j).val)]

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} {b:Bool}
  (H:OddSixCoordinates D T b)

def frameOne (pent:Bool):Finset (Word 5):=if pent then FiveFrame.cycle5 else FiveFrame.normalFrame
def qOne (pent:Bool) (w:Word 4):F:=if w=0∨E5 w∈frameOne pent then 0 else 1

theorem canon_one (one:H.three=false) (pent:Bool)
    (fours:(ellipticFrame.filter (fun w=>isHigh (H.J w).val)).card=if pent then 0 else 2):
    ∃ B:Word 4≃ₗ[F] Word 4,
      (∀ w,ell4 (B w)=qOne pent w) ∧
      (∀ p w,wt (T.eval (H.E (p,B w)))=wt (padTail w+p 1 • (1:Word 6))) :=by
  let L (w:Word 4):Word 5:=tailFive (H.J w).val
  have j (w:Word 4):(H.J w).val∈oddCuts false:=one ▸ (H.J w).property
  have inj:Function.Injective L:=fun x y h=>H.J.injective (Subtype.ext (tail_inj _ _ (j x) (j y) h))
  let S:=ellipticFrame.image L
  have sc:S.card=5:=(Finset.card_image_of_injective _ inj).trans elliptic_frame_card
  have sum:∑ w∈S,w=0:=by
    rw [Finset.sum_image inj.injOn]
    let M:Word 4→ₗ[F] Word 5:=tailFive.comp ((oddCuts H.three).subtype.comp H.J.toLinearMap)
    change (∑ x∈ellipticFrame,M x)=0
    rw [←map_sum,elliptic_frame_sum,map_zero]
  have weightEq (w:Word 4):wt (L w)=wt (H.J w).val:=tail_weight _ (j w)
  have nz (w:Word 5) (hw:w∈S):w≠0:=by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hw
    intro q
    exact (Finset.mem_filter.mp hx).2.1 (inj (q.trans (show L 0=0 by
      change tailFive (H.J 0).val=0; rw [map_zero,Submodule.coe_zero,map_zero]).symm))
  have even (w:Word 5) (hw:w∈S):2∣wt w:=by
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hw
    rw [weightEq]
    exact (by decide +kernel : ∀ y:Word 6,y∈oddCuts false→2∣wt y) _ (j x)
  have ct:(S.filter (fun w=>wt w=4)).card=if pent then 0 else 2:=by
    have t:(S.filter (fun w=>wt w=4))=(ellipticFrame.filter (fun w=>isHigh (H.J w).val)).image L:=by
      ext v
      constructor
      · intro mv
        obtain ⟨s,w⟩:=Finset.mem_filter.mp mv
        obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp s
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,(weightEq a).symm.trans w⟩,rfl⟩
      · intro mv
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp mv
        obtain ⟨a,h⟩:=Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w,a,rfl⟩,(weightEq w).trans h⟩
    rw [t,Finset.card_image_of_injective _ inj,fours]
  obtain ⟨e,chart⟩:∃ e:Equiv.Perm (Fin 5),(frameOne pent).image (FiveFrame.rename e)=S:=by
    cases pent
    · exact FiveFrame.normalize_frame S sc sum even nz ct
    · have no (x:Word 5) (hx:x∈S):wt x=2:=by
        have cap:wt x≤5:=Finset.card_le_univ _
        have w:=even x hx
        have nn:wt x≠0:=fun h=>nz x hx (hammingNorm_eq_zero.mp h)
        have no4:wt x≠4:=fun h=>by
            have hh:x∈S.filter (fun x=>wt x=4):=Finset.mem_filter.mpr ⟨hx,h⟩
            have eq:=Finset.card_eq_zero.mp ct
            rw [eq] at hh
            exact Finset.notMem_empty _ hh
        omega
      exact FiveFrame.normalize_pentagon S sc sum no
  obtain ⟨P,pad⟩:=padTail_equiv
  let A:=P.trans (LinearEquiv.ofEq (oddCuts false) (oddCuts H.three) (by rw [one]))
  let B:=(relabelEven e).trans (A.trans H.J.symm)
  have eval (w:Word 4):(H.J (B w)).val=padTail (relabelEven e w):=by
    change (H.J (H.J.symm (A (relabelEven e w)))).val=_
    rw [H.J.apply_symm_apply]
    exact pad _
  have lv (w:Word 4):L (B w)=FiveFrame.rename e (E5 w):=by
    change tailFive (H.J (B w)).val=_
    rw [eval]
    funext k
    exact rotate_rule e w k
  refine ⟨B,fun w=>?_,fun p w=>?_⟩
  · have mem:L (B w)∈S↔B w∈ellipticFrame:=by
      constructor
      · intro v
        obtain ⟨x,hx,eq⟩:=Finset.mem_image.mp v
        exact inj eq ▸ hx
      · intro v
        exact Finset.mem_image.mpr ⟨_,v,rfl⟩
    have r:B w∈ellipticFrame↔E5 w∈frameOne pent:=by
      rw [←mem,lv,←chart]
      simp
    have bits : ∀ w:Word 4,ell4 w=if w=0∨w∈ellipticFrame then 0 else 1:=by decide
    rw [bits,qOne]
    exact if_congr (or_congr B.map_eq_zero_iff r) rfl rfl
  · rw [←coordinate_permute_wt H.perm,H.valLaw,eval,pad_rename_wt]

end Binary57.Chart.OddSixCoordinates
