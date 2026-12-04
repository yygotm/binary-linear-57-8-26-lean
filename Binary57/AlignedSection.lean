import Binary57.CostSection
import Binary57.CostScalar
import Binary57.FixedResidual
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def lastBit : Word 1 ≃ₗ[F] F where
  toFun x := x 0
  invFun a := fun _ => a
  left_inv x := funext (fun i => by rw [Subsingleton.elim i 0])
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bitSplit : Word 7 ≃ₗ[F] (Word 6×F) :=
  (Binary60.splitWords 6 1).trans ((LinearEquiv.refl F (Word 6)).prodCongr lastBit)

theorem split_number : ∀ x : Fin 128,bitSplit (unpack x.val)=
    (unpack (x.val%64),fieldBit (x.val≥64)) := by decide +kernel

structure Aligned {C : BinaryCode 57} (c : C) (i : Fin 9) where
  K : Word 7 →ₗ[F] C
  Q : Word 6 → F
  n : wt c.val=heavyN i
  deg : degreeLE 2 Q
  zero : heavyN i=48 → Q 0=0
  weights : ∀ x : Fin 128,hammingNorm (outsideL c (K (unpack x.val)))=(modelWeights i)[x.val]!
  parity : ∀ x,dot (K x).val c.val=(bitSplit x).2
  form : ∀ x,halfBit (K x).val=Q (bitSplit x).1 + if heavyN i=46 ∧ (bitSplit x).2=0 then Q 0 else 0
  inj : Function.Injective ((outsideL c).comp K)

theorem align_section {C : BinaryCode 57} (ev : ∀ x : C,2∣wt x.val) (c : C) {i : Fin 9}
    (n : wt c.val=heavyN i) (φ : Word 7 ≃ₗ[F] (outsideL c).range)
    (w : ∀ x : Fin 128,hammingNorm (φ (unpack x.val)).val=(modelWeights i)[x.val]!) : Nonempty (Aligned c i) := by
  obtain ⟨l,lift⟩ := lift_residual φ
  let L := l.comp bitSplit.symm.toLinearMap
  have par (x : Word 7) : dot (l x).val c.val=(bitSplit x).2 := by
    obtain ⟨t,rfl⟩ := cube7.surjective x
    rw [←outside_val _ _ (ev _)]
    change ((hammingNorm (outsideL c (l (unpack t.val)))):F)=(bitSplit (unpack t.val)).2
    rw [lift,w,split_number]
    apply ZMod.val_injective; rw [ZMod.val_natCast,weightParity]
    change t.val/64=(fieldBit (decide (t.val≥64))).val
    exact (by decide : ∀ t : Fin 128,t.val/64=(fieldBit (decide (t.val≥64))).val) _
  have pr (z : Word 6) (y : F) : dot (L (z,y)).val c.val=y := by simpa [L] using par (bitSplit.symm (z,y))
  obtain ⟨P,Q,d,z,wo,f⟩ := normalize_section ev c L pr (n ▸ n_values i)
  let K := P.comp bitSplit.toLinearMap
  have out (x : Word 7) : outsideL c (K x)=(φ x).val := by
    change outsideL c (P (bitSplit x))=_
    rw [wo]; simp [L,lift]
  refine ⟨⟨K,Q,n,d,fun eq => z (n.trans eq),fun x => (congrArg hammingNorm (out _)).trans (w x),?_,?_,
      fun x y h => φ.injective (Subtype.ext ((out x).symm.trans (h.trans (out y))))⟩⟩
  · intro x; rw [←outside_val _ _ (ev _),out,←lift,outside_val _ _ (ev _)]; exact par x
  · intro x; rw [←n]; exact f _ _

namespace Aligned
variable {C : BinaryCode 57} {c : C} {i : Fin 9} (A : Aligned c i)

theorem apart {x : Word 7} (nz : x≠0) : A.K x≠0 ∧ A.K x+c≠0 := by
  have cn : outsideL c c=0 := by ext j; exact (Finset.mem_filter.mp j.property).2
  have pos : outsideL c (A.K x)≠0 := fun e => nz (A.inj (e.trans ((outsideL c).comp A.K).map_zero.symm))
  constructor
  · intro e; exact pos (e ▸ (outsideL c).map_zero)
  · intro e; have z := congrArg (outsideL c) e; rw [map_add,map_zero,cn,add_zero] at z; exact pos z

theorem pair_sum (hk : rank C=8) {B : Type*} [AddCommMonoid B] (f : C → B) :
    ∑ x : C,f x=∑ x : Word 7,(f (A.K x)+f (A.K x+c)) := by
  let L : (Word 7×F) →ₗ[F] C := (A.K.comp (LinearMap.fst F _ _))+(LinearMap.snd F _ _).smulRight c
  have cn : c≠0 := by intro z; have h := A.n; rw [z] at h; have := n_values i; simp [wt] at h; omega
  have lin (x : Word 7) (y : F) : L (x,y)=A.K x+y • c := rfl
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ zero
    rcases (by decide : ∀ b : F,b=0 ∨ b=1) y with rfl|rfl
    · rw [lin,zero_smul,add_zero] at zero
      have h : x=0 := by by_contra ne; exact (A.apart ne).1 zero
      simp [h]
    · rw [lin,one_smul] at zero
      by_cases h : x=0
      · simp [h,cn] at zero
      · exact ((A.apart h).2 zero).elim
  have surj : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp; apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self]
    exact hk.symm
  let e := LinearEquiv.ofBijective L ⟨inj,surj⟩
  rw [←e.toEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [Binary60.Quotient.sum_bits]
  apply Finset.sum_congr rfl; intro x _
  change f (A.K x+(0:F) • c)+f (A.K x+(1:F) • c)=_
  simp

end Aligned
end Binary57.Cost
