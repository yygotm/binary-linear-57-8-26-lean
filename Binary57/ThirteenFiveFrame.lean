import Binary57.ThirteenFiveLayout
import Binary57.OddThirteenCommon

namespace Binary57.ThirteenFive
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EightOdd NineQuotient28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

variable {L:Submodule F (Word 6)}

noncomputable def gamma (A:L→ₗ[F] Word 8) (Q:L→F):Finset (Word 8):=
  ((Finset.univ:Finset L).filter (fun x=>x≠0∧Q x=0)).image A

theorem gamma_iff (A:L→ₗ[F] Word 8) (inj:Function.Injective A) (Q:L→F) (x:L):
    A x∈gamma A Q↔x≠0∧Q x=0:=by
  unfold gamma
  constructor
  · intro m
    obtain ⟨y,n,e⟩:=Finset.mem_image.mp m
    exact inj e ▸ (Finset.mem_filter.mp n).2
  · intro n
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩,rfl⟩

theorem frame_from_map (A:L→ₗ[F] Word 8) (inj:Function.Injective A)
    (Q:L→F) (dim:Module.finrank F L=4) (deg:degreeLE 2 Q) (qz:Q 0=0)
    (gauss:(∑ x:L,sign (Q x))= -4)
    (inc:∀ i:Fin 8,(∑ x:L,if Q x=0 then ((A x i).val:ℤ) else 0)=2):
    ModelInput.FrameProperties (gamma A Q):=by
  obtain ⟨E,form⟩:=auxiliary_quad4 Q deg qz dim true gauss
  let B:=A.comp E.toLinearMap
  have bi:Function.Injective B:=inj.comp E.injective
  let Γ:=gamma A Q
  have same:Γ=ellipticFrame.image B:=by
    ext y
    change y∈gamma A Q↔y∈ellipticFrame.image B
    unfold gamma
    rw [Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨x,k,rfl⟩
      obtain ⟨n,z⟩:=(Finset.mem_filter.mp k).2
      obtain ⟨v,rfl⟩:=E.surjective x
      exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,E.map_ne_zero_iff.mp n,(form v).symm.trans z⟩,rfl⟩
    · rintro ⟨v,k,rfl⟩
      obtain ⟨n,z⟩:=(Finset.mem_filter.mp k).2
      exact ⟨E v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,E.map_ne_zero_iff.mpr n,(form v).trans z⟩,rfl⟩
  have ci (i:Fin 8):(∑ x∈Γ,((x i).val:ℤ))=2:=by
    change (∑ x∈gamma A Q,((x i).val:ℤ))=2
    rw [gamma,Finset.sum_image inj.injOn,Finset.sum_filter]
    have e (x:L):(if x≠0∧Q x=0 then ((A x i).val:ℤ) else 0)=
        (if Q x=0 then ((A x i).val:ℤ) else 0):=by
      by_cases z:x=0
      · subst x
        simp [map_zero,qz]
      · simp only [z,ne_eq,not_false_eq_true,true_and]
    exact (Finset.sum_congr rfl (fun x _=>e x)).trans (inc i)
  change ModelInput.FrameProperties Γ
  refine ⟨?_,?_,?_,?_,?_,ci⟩
  · rw [same,Finset.card_image_of_injective _ bi,elliptic_frame_card]
  · rw [same,Finset.sum_image bi.injOn,←map_sum,elliptic_frame_sum,map_zero]
  · intro x hx y hy ne xy
    rw [same] at hx hy xy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨c,hc,e⟩:=Finset.mem_image.mp xy
    have q : ∀ a b:Word 4,a≠0 → ell4 a=0 → b≠0 → ell4 b=0 → a≠b →
        ¬(a+b≠0 ∧ ell4 (a+b)=0):=by decide +kernel
    have n:=bi (e.trans (map_add B a b).symm)
    rw [n] at hc
    exact q a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2
      (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
      (fun h=>ne (congrArg B h)) (Finset.mem_filter.mp hc).2
  · rw [same]
    intro z
    obtain ⟨v,vm,e⟩:=Finset.mem_image.mp z
    have t:=bi (e.trans B.map_zero.symm)
    exact (Finset.mem_filter.mp vm).2.1 t
  · simp only [wt,norm_eq_sum,Nat.cast_sum,Finset.sum_comm (t:=Finset.univ),ci,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    decide

def maskP : Word 8:=bits8 6
def maskB : Word 8:=bits8 24
def maskD : Word 8:=bits8 96
def maskW : Word 8:=bits8 30

theorem five_twos : ∀ x:Word 8,fiveSpace x→wt x=2→
    x∈({maskP,maskB,maskD,bits8 160,bits8 192}:Finset (Word 8)):=by decide +kernel

theorem five_radical : ∀ x:Word 8,fiveSpace x→
    ((∀ y:Word 8,fiveSpace y→dot x y=0)↔x=0∨x=maskW):=by
   
  have law : ∀ x:Word 8,fiveSpace x→
    ((dot x maskP=0 ∧ dot x maskB=0 ∧ dot x maskD=0 ∧
       dot x (bits8 160)=0 ∧ dot x (bits8 51)=0)↔x=0∨x=maskW):=by decide +kernel
  intro x xm
  rw [←law x xm]
  constructor
  · intro h
    exact ⟨h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)⟩
  · intro h y ym
    have r: x=0∨x=maskW:=(law x xm).mp h
    rcases r with r|r
    · rw [r,dot]; simp
    · rw [r]
      exact (by decide +kernel : ∀ y:Word 8,fiveSpace y→dot maskW y=0) y ym

end Binary57.ThirteenFive
