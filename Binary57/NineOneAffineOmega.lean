import Binary57.NineOneFibreForm
import Mathlib.GroupTheory.Perm.Sign
namespace Binary57.Chart.OneProjection.AffineOmega
open Binary58 BinaryBasics CodeArithmetic Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

def bits (a:ℕ):Word 4:=fun i=>if a.testBit i.val then 1 else 0

def omegaPoint (j:Fin 6):Word 4:=bits (![3,13,14,7,11,12] j)

theorem omega_injective : Function.Injective omegaPoint:=by decide +kernel
theorem omega_exact : ∀ x:Word 4,hyp4 x=1 ↔ ∃ j:Fin 6,omegaPoint j=x:=by decide +kernel
theorem pair_unique : ∀ x:Word 4,x≠0→∃ a b:Fin 6,a<b ∧ omegaPoint a+omegaPoint b=x:=by decide +kernel

structure Aff where
  linear : Word 4 ≃ₗ[F] Word 4
  shift : Word 4

def Aff.eval (A:Aff) (x:Word 4):Word 4:=A.linear x+A.shift

def Aff.toEquiv (A:Aff):Word 4≃Word 4:=A.linear.toEquiv.trans (Equiv.addRight A.shift)

def Aff.after (A B:Aff):Aff := ⟨B.linear.trans A.linear,A.linear B.shift+A.shift⟩

theorem Aff.after_eval (A B:Aff) (x:Word 4):(A.after B).eval x=A.eval (B.eval x):=by
  simp only [Aff.after,Aff.eval,LinearEquiv.trans_apply,map_add,add_assoc]

def transLin (d l:Word 4):Word 4→ₗ[F] Word 4 :=
  LinearMap.id+(Binary60.dotLin l).smulRight d

theorem trans_apply (d l x:Word 4) : transLin d l x=x+dot l x • d:=by
  change x+dot x l • d=_
  rw [dot_comm x l]

noncomputable def transEquiv (d l:Word 4) (ort:dot l d=0) : Word 4≃ₗ[F] Word 4 := by
  have sq:Function.Involutive (transLin d l):=by
    intro x
    simp only [trans_apply,dot_add_right,map_add]
    have p:dot l (dot l x • d)=0:=by
      rw [dot_comm l]
      change Binary60.dotLin l (dot l x • d)=0
      rw [map_smul,show Binary60.dotLin l d=0 from (dot_comm d l).trans ort,smul_zero]
    rw [p,zero_smul,add_zero,add_assoc,←add_smul,CharTwo.add_self_eq_zero,zero_smul,add_zero]
  exact LinearEquiv.ofBijective (transLin d l) sq.bijective

theorem candidate_swap : ∀ i j:Fin 6,i≠j→∃ (l:Word 4) (b:F),
    dot l (omegaPoint i+omegaPoint j)=0 ∧
    ∀ k:Fin 6,dot l (omegaPoint k)+b=(if k=i ∨ k=j then 1 else 0) := by decide +kernel

theorem extend_swap (i j:Fin 6) (ij:i≠j):
    ∃ A:Aff,∀ k,A.eval (omegaPoint k)=omegaPoint (Equiv.swap i j k) := by
  obtain ⟨l,b,ort,law⟩:=candidate_swap i j ij
  let d:=omegaPoint i+omegaPoint j
  let A:Aff:=⟨transEquiv d l ort,b • d⟩
  refine ⟨A,fun k=>?_⟩
  change transLin d l (omegaPoint k)+b • d=_
  rw [trans_apply,add_assoc,←add_smul,law]
  have zz (x:Word 4):x+x=0:=by funext k; exact CharTwo.add_self_eq_zero _
  by_cases x:k=i
  · subst k
    rw [if_pos (Or.inl rfl),one_smul,Equiv.swap_apply_left]
    dsimp only [d]
    rw [←add_assoc,zz,zero_add]
  · by_cases y:k=j
    · subst k
      rw [if_pos (Or.inr rfl),one_smul,Equiv.swap_apply_right]
      dsimp only [d]
      rw [add_comm (omegaPoint i),←add_assoc,zz,zero_add]
    · rw [if_neg (not_or.mpr ⟨x,y⟩),zero_smul,add_zero,Equiv.swap_apply_of_ne_of_ne x y]

theorem extend_perm (p:Equiv.Perm (Fin 6)) :
    ∃ A:Aff,∀ k,A.eval (omegaPoint k)=omegaPoint (p k) := by
  induction p using Equiv.Perm.swap_induction_on with
  | one =>
    exact ⟨⟨LinearEquiv.refl F _,0⟩,fun _=>by simp [Aff.eval]⟩
  | swap_mul p i j ne H =>
    obtain ⟨A,a⟩:=H
    obtain ⟨B,b⟩:=extend_swap i j ne
    exact ⟨B.after A,fun k=>by rw [Aff.after_eval,a,b]; rfl⟩

theorem q_preserved (p:Equiv.Perm (Fin 6)) (A:Aff)
    (law:∀ k,A.eval (omegaPoint k)=omegaPoint (p k)) (x:Word 4):
    hyp4 (A.eval x)=hyp4 x := by
  have eq:hyp4 (A.eval x)=1 ↔ hyp4 x=1:=by
    rw [omega_exact,omega_exact]
    constructor
    · rintro ⟨i,h⟩
      obtain ⟨k,rfl⟩:=p.surjective i
      refine ⟨k,A.toEquiv.injective ?_⟩
      exact (law k).trans h
    · rintro ⟨i,rfl⟩
      exact ⟨p i,(law i).symm⟩
  rcases Binary60.Low.bitCases (hyp4 x) with r|r
  · rw [r] at eq ⊢
    exact (Binary60.Low.bitCases _).resolve_right (fun e=>zero_ne_one (eq.mp e))
  · exact (eq.mpr r).trans r.symm

theorem bit_pair :
    ∀ a b:Fin 6,a≠b→∀ j:Fin 6,
      insideBit (omegaPoint a+omegaPoint b) (omegaPoint j) 1=
      if j=a ∨ j=b then 0 else 1 :=
  by decide +kernel

theorem affine_zero_on_omega :
    ∀ (a:Word 4) (b:F),(∀ i:Fin 6,dot a (omegaPoint i)+b=0) → a=0 ∧ b=0 :=by decide +kernel

theorem degree_one_agree {f g:Word 4→F} (df:degreeLE 1 f) (dg:degreeLE 1 g)
    (eq:∀ i,f (omegaPoint i)=g (omegaPoint i)) : f=g := by
  obtain ⟨a,fa'⟩:=Binary60.affine_character df
  obtain ⟨b,gb'⟩:=Binary60.affine_character dg
  let c:=f 0
  let d:=g 0
  have fa (x):f x=dot a x+c:=(fa' x).trans (congrArg (·+c) (dot_comm _ _))
  have gb (x):g x=dot b x+d:=(gb' x).trans (congrArg (·+d) (dot_comm _ _))
  have z:∀ i,dot (a+b) (omegaPoint i)+(c+d)=0:=by
    intro i
    have h:=eq i
    rw [fa,gb] at h
    rw [dot_add_left]
    exact (by decide : ∀ a b c d:F,a+c=b+d→a+b+(c+d)=0) _ _ _ _ h
  obtain ⟨u,v⟩:=affine_zero_on_omega (a+b) (c+d) z
  have ab:a=b:=(add_eq_zero_iff_eq _ _).mp u
  have cd:c=d:=(by decide : ∀ a b:F,a+b=0 → a=b) _ _ v
  funext x
  rw [fa,gb,ab,cd]

end Binary57.Chart.OneProjection.AffineOmega
