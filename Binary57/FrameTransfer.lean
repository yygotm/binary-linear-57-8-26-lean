import Binary57.FiveFrame
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

def joinL {X : Type*} [AddCommMonoid X] [Module F X] {n m}
    (u : X →ₗ[F] Word n) (v : X →ₗ[F] Word m) : X →ₗ[F] Word (n+m) where
  toFun x := Fin.append (u x) (v x)
  map_add' a b := by
    ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' s a := by
    ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem join_weight {X : Type*} [AddCommMonoid X] [Module F X] {n m}
    (u : X →ₗ[F] Word n) (v : X →ₗ[F] Word m) (x : X) :
    wt (joinL u v x)=wt (u x)+wt (v x) := by
  simp only [wt,norm_eq_sum]
  rw [Fin.sum_univ_add]; simp [joinL]

def omitSite {n : ℕ} (i : Fin (n+1)) : Word (n+1) →ₗ[F] Word n :=
  LinearMap.pi (fun j => LinearMap.proj (R:=F) (φ:=fun _ : Fin (n+1) => F) (i.succAbove j))

theorem omit_weight {n} (i : Fin (n+1)) (x : Word (n+1)) :
    (x i).val+wt (omitSite i x)=wt x := by
  unfold wt; simp only [norm_eq_sum]; exact (Fin.sum_univ_succAbove (fun j => (x j).val) i).symm

namespace FiveFrame
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

def frameL : C →ₗ[F] Word 5 := A.eval.comp ((LinearMap.fst F (Word 4) (Word 4)).comp D.coords.symm.toLinearMap)

theorem frame_at (z u : Word 4) : A.frameL (D.word z u)=A.eval z := by simp [frameL,Chart.word]

theorem frame_weight (hk : rank C=8) (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96) (x : C) :
    (halfBit x.val=0 ∧ (wt (A.frameL x)=0 ∨ wt (A.frameL x)=4)) ∨
    (halfBit x.val=1 ∧ wt (A.frameL x)=2) := by
  obtain ⟨⟨z,u⟩,rfl⟩ := D.coords.surjective x
  change (halfBit (D.word z u).val=0 ∧ _) ∨ (halfBit (D.word z u).val=1 ∧ _)
  rw [D.q_fibre hk ev ell]
  have frame : A.frameL (D.coords (z,u))=A.eval z := A.frame_at z u
  rw [frame,A.increment ev]
  by_cases hz : z=0
  · simp [hz,D.q_zero]
  · rcases (by decide : ∀ b : F,b=0 ∨ b=1) (D.q z) with e|e <;> simp [hz,e]

def extra (i : Fin 5) : Word 5 →ₗ[F] Word 4 :=
  LinearMap.pi (fun j => LinearMap.proj (R:=F) (φ:=fun _ : Fin 5 => F) i +
    LinearMap.proj (R:=F) (φ:=fun _ : Fin 5 => F) (i.succAbove j))

 

theorem no_frame_column (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96) (i : Fin 5) (p : Fin 57)
    (eq : ∀ x : C,x.val p=A.frameL x i) : False := by
  let f := joinL ((omitSite p).comp C.subtype) ((extra i).comp A.frameL)
  have tab : ∀ i : Fin 5,∀ v : Word 5,
      (wt v=0 ∨ wt v=4 → (v i).val≤wt (extra i v)) ∧
      (wt v=2 → (v i).val+2≤wt (extra i v)) := by decide +kernel
  have low (x : C) (nz : x≠0) : 28≤wt (f x) := by
    have lo := hd _ x.property (fun he => nz (Subtype.ext he))
    have cut := omit_weight p x.val
    rw [eq] at cut
    change 26≤wt x.val at lo
    have bit := ev x; change 2 ∣ wt x.val at bit
    obtain ⟨q,w⟩|⟨_,w⟩ := A.frame_weight hk ev ell x
    · have div : 2 ∣ wt x.val/2 := (ZMod.natCast_eq_zero_iff _ 2).mp q
      have t := (tab i (A.frameL x)).1 w
      dsimp only [f]; rw [join_weight]; change 28≤wt (omitSite p x.val)+wt (extra i (A.frameL x))
      omega
    · have t := (tab i (A.frameL x)).2 w
      dsimp only [f]; rw [join_weight]; change 28≤wt (omitSite p x.val)+wt (extra i (A.frameL x))
      omega
  have inj : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x he; by_contra nz
    have b := low x nz; rw [he] at b; simp [wt] at b))
  apply Binary60.noCode60_unconditional
  exact ⟨f.range,(LinearMap.finrank_range_of_inj inj).trans hk,fun _ ⟨x,eq⟩ hn =>
    eq ▸ low x (fun zero => hn (eq ▸ (zero ▸ f.map_zero)))⟩

end FiveFrame
end Binary57
