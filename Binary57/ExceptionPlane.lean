import Binary57.SevenGood
import Binary57.ThirtyHull
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
variable {C : BinaryCode 57}
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

 
structure ExceptionPlane (C : BinaryCode 57) where
  p : Fin 57
  c : C
  e : C
  d : C
  represents : ∀ x:C,dot x.val c.val=x.val p
  cw : wt c.val=26
  ew : wt e.val=44
  dw : wt d.val=42
  sum : e+d=c
  ep : e.val p=0
  dp : d.val p=0

theorem elliptic_exception_plane (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (br : delta C=120) (hr : Module.finrank F (radical C)=0) (top : ∀ x:C,wt x.val≤44) :
    Nonempty (ExceptionPlane C) := by
  obtain ⟨k,g⟩:=elliptic_seven_good hk hd ev hf hi br hr top
  rw [good_card hi] at g
  obtain ⟨p,mp,ng⟩ : ∃ p∈nonsing C, ¬ Good p (rep C p) := by
    by_contra! all
    rw [Finset.filter_true_of_mem all,k] at g; contradiction
  obtain ⟨cw,e,d,w,v,sum,ep,dp⟩:=(good_or_bad hk hd ev hf hi top p mp).resolve_right ng
  exact ⟨⟨p,rep C p,e,d,rep_at (Finset.mem_filter.mp (Finset.mem_filter.mp mp).1).2,
    cw,w,v,sum,ep,dp⟩⟩

namespace ExceptionPlane
variable (A : ExceptionPlane C)
abbrev H := hyper C A.p
def inc : A.H →ₗ[F] C := Submodule.inclusion (fun _ m=>(hyper_member.mp m).1)
theorem cp : A.c.val A.p=0 := by
  rw [←A.sum]; change A.e.val A.p + A.d.val A.p=0; rw [A.ep,A.dp,add_zero]
def cH : A.H := ⟨A.c.val,hyper_member.mpr ⟨A.c.property,A.cp⟩⟩
def eH : A.H := ⟨A.e.val,hyper_member.mpr ⟨A.e.property,A.ep⟩⟩
def dH : A.H := ⟨A.d.val,hyper_member.mpr ⟨A.d.property,A.dp⟩⟩
abbrev pr := puncture A.c.val A.H
abbrev E := A.pr.range
abbrev imageWord : A.H →ₗ[F] A.E := A.pr.rangeRestrict
theorem selfRad : A.cH∈radical A.H := fun y=>(A.represents (A.inc y)).trans (hyper_member.mp y.property).2
theorem q_c : halfBit A.c.val=1 := by
  change ((wt A.c.val/2:ℕ):F)=1; rw [A.cw]; decide
theorem residual_data (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C)) :
    rank A.E=6 ∧ effective A.E=30 ∧ HasMinDistanceAtLeast A.E 14 ∧ ∀ y:A.E,2∣wt y.val := by
  rcases selected_shortening hk hd ev hf hi A.p A.c A.represents A.q_c (by rw [A.cw]; decide) with
    ⟨_,t,tc,rk,eff,dist,par⟩|⟨w,_⟩
  · rw [tc] at rk eff dist par; exact ⟨rk,eff,dist,par⟩
  · have := A.cw; omega
theorem residual_high_weight : wt (A.imageWord A.eH).val=30 := by
  have eq := projected_pair A.cH A.eH
  have dc : A.eH.val+A.cH.val=A.d.val := by
    change A.e.val+A.c.val=A.d.val; rw [←A.sum]; funext i; exact (by decide : ∀ a b:F,a+(a+b)=b) _ _
  change wt A.eH.val+wt (A.eH.val+A.cH.val)=wt A.cH.val+2*wt (A.imageWord A.eH).val at eq
  rw [dc] at eq
  change wt A.e.val+wt A.d.val=wt A.c.val+2*wt (A.imageWord A.eH).val at eq
  rw [A.ew,A.dw,A.cw] at eq; omega
theorem residual_hull (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C)) :
    Module.finrank F (radical A.E)≤4 := by
  obtain ⟨rk,eff,dist,par⟩:=A.residual_data hk hd ev hf hi
  exact Thirty.hull_dim rk eff.le dist par _ A.residual_high_weight

theorem residual_kernel (hd : HasMinDistanceAtLeast C 26) : A.pr.ker=Submodule.span F {A.cH} :=
  residual_ker (fun x m => hd x (hyper_member.mp m).1) A.cH (by change wt A.c.val<2*26; rw [A.cw]; decide)

def evalE := (Binary60.dotLin A.e.val).comp A.H.subtype
theorem descends (hd : HasMinDistanceAtLeast C 26) : A.pr.ker ≤ A.evalE.ker := by
  rw [A.residual_kernel hd,Submodule.span_le]
  intro x m; obtain rfl := Set.mem_singleton_iff.mp m
  change dot A.c.val A.e.val=0
  rw [dot_comm,A.represents,A.ep]
noncomputable def residualLine (hd : HasMinDistanceAtLeast C 26) : A.E →ₗ[F] F :=
  (A.pr.ker.liftQ A.evalE (A.descends hd)).comp A.pr.quotKerEquivRange.symm.toLinearMap
theorem residualLine_at (hd : HasMinDistanceAtLeast C 26) (x:A.H) :
    A.residualLine hd (A.imageWord x)=dot x.val A.e.val := by
  change A.pr.ker.liftQ A.evalE (A.descends hd) (A.pr.quotKerEquivRange.symm ⟨A.pr x,_⟩)=_
  rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl
end ExceptionPlane
end Binary57.Marks
