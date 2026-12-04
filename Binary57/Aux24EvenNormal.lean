import Binary57.PlaneDualAxes
import Binary57.SixAuxOddCheck
import Mathlib.Algebra.CharP.Pi
namespace Binary57.EightEven
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2350000

def axialMu (k:Fin 4) (x:Plane):F:=if k=0 then 0 else x 0
def axialNu (k:Fin 4) (x:Plane):F:=if k=2 then x 1 else if k=3 then x 0 else 0
def axialQ (k:Fin 4) (x:XY):F:=dot x.1 x.2+axialMu k x.1+axialNu k x.2

def axialWt (mu nu:Plane→F) (p:Layout):ℕ:=
  (if p.1.1=0 then 4*(nu p.1.2+p.2 0).val else 2)+
  (if p.1.2=0 then 4*(mu p.1.1+p.2 1).val else 2)

def anisSum (p:Layout):F:=anis p.1.1+anis p.1.2+anis p.2

private theorem plane_basis' {a b:Plane} (an:a≠0) (bn:b≠0) (ab:a≠b):
    ∃ E:Plane≃ₗ[F] Plane,E (unit 2 0)=a ∧ E (unit 2 1)=b :=by
  let P:=pairSpan a b
  have i:Function.Injective P:=pairSpan_injective a b an bn ab
  exact ⟨LinearEquiv.ofBijective P ⟨i,Finite.surjective_of_injective i⟩,
    by change pairSpan a b (unit 2 0)=a; simp [pairSpan,unit],
    by change pairSpan a b (unit 2 1)=b; simp [pairSpan,unit]⟩

private theorem axialChoices (mu nu:Plane→ₗ[F] F) (mn:mu≠0):
    ∃ k:Fin 4,∃ X Y:Plane≃ₗ[F] Plane,
      (∀ x y,dot (X x) (Y y)=dot x y) ∧
      (∀ x,mu (X x)=axialMu k x) ∧ (∀ y,nu (Y y)=axialNu k y) :=by
  obtain ⟨a,m⟩:=dual_vector mu
  have an:a≠0:=fun h=>mn (LinearMap.ext (fun x=>by rw [m,h]; simp [dot]))
  have select (b:Plane) (bn:b≠0) (ab:a≠b) (k:Fin 4) (kn:k≠0)
      (q0:nu a=axialNu k (unit 2 0)) (q1:nu b=axialNu k (unit 2 1)):
      ∃ k:Fin 4,∃ X Y:Plane≃ₗ[F] Plane,
        (∀ x y,dot (X x) (Y y)=dot x y) ∧
        (∀ x,mu (X x)=axialMu k x) ∧ (∀ y,nu (Y y)=axialNu k y) :=by
    obtain ⟨Y,y0,y1⟩:=plane_basis' an bn ab
    obtain ⟨X,d⟩:=dual_change Y
    refine ⟨k,X,Y,d,fun x=>?_,fun y=>?_⟩
    · rw [m,←y0,dot_comm,d,axialMu,if_neg kn]
      exact (by decide : ∀ x:Plane,dot x (unit 2 0)=x 0) x
    · have h:nu (Y y)=y 0*nu a+y 1*nu b:=by
        conv_lhs => rw [SixOddRankFive.word_two_coords y]
        rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,y0,y1,smul_eq_mul,smul_eq_mul]
      rw [h,q0,q1]
      exact (by decide +kernel : ∀ k:Fin 4,∀ y:Plane,y 0*axialNu k (unit 2 0)+
        y 1*axialNu k (unit 2 1)=axialNu k y) k y
  by_cases nz:nu=0
  · obtain ⟨b,bn,ab⟩:∃ b:Plane,b≠0∧a≠b:=(by decide : ∀ a:Plane,∃ b:Plane,b≠0∧a≠b) a
    exact select b bn ab 1 (by decide) (by rw [nz]; rfl) (by rw [nz]; rfl)
  · obtain ⟨v,eq⟩:=dual_vector nu
    have vn:v≠0:=fun h=>nz (LinearMap.ext (fun x=>by rw [eq,h]; simp [dot]))
    by_cases s:nu a=0
    · obtain ⟨b,b1⟩:∃ b:Plane,dot v b=1:=(by decide : ∀ v:Plane,v≠0→∃ b:Plane,dot v b=1) v vn
      have q:nu b=1:=(eq b).trans b1
      refine select b (fun h=>by rw [h,map_zero] at q; exact (zero_ne_one : (0:F)≠1) q)
        (fun e=>zero_ne_one (s.symm.trans (e ▸ q))) 2 (by decide) ?_ ?_
      · exact s
      · exact q
    · obtain ⟨b,bn,b0⟩:∃ b:Plane,b≠0∧dot v b=0:=(by decide : ∀ v:Plane,∃ b:Plane,b≠0∧dot v b=0) v
      have q:nu b=0:=(eq b).trans b0
      exact select b bn (fun e=>s (e.symm ▸ q)) 3 (by decide) ((Binary60.Low.bitCases _).resolve_left s) q

structure AxisModel (mu nu:Plane→ₗ[F] F) where
  kind:Fin 4
  E:Layout≃ₗ[F] Layout
  low:XY≃ₗ[F] XY
  atLow:∀ x,E (x,0)=(low x,0)
  same:∀ p,(E p).2=0↔p.2=0
  distinguished:E (0,1)=(0,1)
  quad:∀ p,anisSum (E p)=anisSum p
  mass:∀ p,axialWt mu nu (E p)=axialWt (axialMu kind) (axialNu kind) p
  aux:∀ x,dot (low x).1 (low x).2+mu (low x).1+nu (low x).2=axialQ kind x

private theorem direct_model (mu nu:Plane→ₗ[F] F) (mn:mu≠0):
    Nonempty (AxisModel mu nu) :=by
  obtain ⟨k,X,Y,d,m,n⟩:=axialChoices mu nu mn
  let U:=X.prodCongr Y
  let E:=U.prodCongr (LinearEquiv.refl F Plane)
  have z: E (0,1)=(0,1):=Prod.ext U.map_zero rfl
  refine ⟨⟨k,E,U,fun _=>rfl,fun _=>Iff.rfl,z,fun p=>?_,fun p=>?_,fun x=>?_⟩⟩
  · change anis (X p.1.1)+anis (Y p.1.2)+anis p.2=_
    have t : ∀ a b:Plane,(a=0↔b=0)→anis a=anis b:=by decide
    rw [t _ _ X.map_eq_zero_iff,t _ _ Y.map_eq_zero_iff]
    rfl
  · unfold axialWt
    change (if X p.1.1=0 then 4*(nu (Y p.1.2)+p.2 0).val else 2)+
      (if Y p.1.2=0 then 4*(mu (X p.1.1)+p.2 1).val else 2)=_
    rw [m,n,if_congr X.map_eq_zero_iff rfl rfl,if_congr Y.map_eq_zero_iff rfl rfl]
  · change dot (X x.1) (Y x.2)+mu (X x.1)+nu (Y x.2)=_
    rw [d,m,n]
    rfl

def swapTwo : Plane≃ₗ[F] Plane where
  toFun:=WittCoordinates.row
  invFun:=WittCoordinates.row
  left_inv:=by decide
  right_inv:=by decide
  map_add':=by decide
  map_smul':=by decide

theorem normalize_axial (mu nu:Plane→ₗ[F] F):Nonempty (AxisModel mu nu) :=by
  by_cases mn:mu=0
  · by_cases nn:nu=0
    · subst mu
      subst nu
      exact ⟨⟨0,LinearEquiv.refl _ _,LinearEquiv.refl _ _,fun _=>rfl,fun _=>Iff.rfl,rfl,
        fun _=>rfl,fun _=>rfl,fun _=>by unfold axialQ; simp [axialMu,axialNu]⟩⟩
    · obtain ⟨H⟩:=direct_model nu mu nn
      let S:=LinearEquiv.prodComm F Plane Plane
      let E:=H.E.trans (S.prodCongr swapTwo)
      refine ⟨⟨H.kind,E,H.low.trans S,fun x=>?_,fun x=>?_,?_,fun x=>?_,fun x=>?_,fun x=>?_⟩⟩
      · change (S (H.E (x,0)).1,swapTwo (H.E (x,0)).2)=(S (H.low x),0)
        rw [H.atLow,swapTwo.map_zero]
      · change swapTwo (H.E x).2=0↔_
        rw [swapTwo.map_eq_zero_iff,H.same]
      · change (S (H.E (0,1)).1,swapTwo (H.E (0,1)).2)=(0,1)
        rw [H.distinguished,S.map_zero]
        exact Prod.ext rfl (by decide : swapTwo (1:Plane)=1)
      · have t:∀ p:Layout,anisSum (S p.1,swapTwo p.2)=anisSum p:=by decide +kernel
        exact (t (H.E x)).trans (H.quad x)
      · have t (p:Layout):axialWt mu nu (S p.1,swapTwo p.2)=axialWt nu mu p:=by
          unfold axialWt
          exact add_comm _ _
        exact (t (H.E x)).trans (H.mass x)
      · change dot (H.low x).2 (H.low x).1+mu (H.low x).2+nu (H.low x).1=axialQ H.kind x
        rw [dot_comm]
        exact (by abel : _=dot (H.low x).1 (H.low x).2+nu (H.low x).1+mu (H.low x).2).trans (H.aux x)
  · exact direct_model mu nu mn

theorem axial_gauss : ∀ k:Fin 4,(∑ x:XY,sign (axialQ k x))=if k=3 then -4 else 4:=by decide +kernel

end Binary57.EightEven
