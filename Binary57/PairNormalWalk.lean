import Binary57.PairNormalBase
namespace Binary57.PairNormal
open BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def dirs (code:Nat):List V := (List.range 4).map (fun i=>pt ((code >>> (6*i)) % 64))
def walk : List V→V→V
  | [],x=>x
  | a::t,x=>walk t (reflect a x)

def valid (code:Nat) : Prop := ∀ a∈dirs code,Q a=1 ∨ a=0
instance (code:Nat) : Decidable (valid code) := by
  unfold valid
  infer_instance

theorem linearWalk (t:List V) (h:∀ a∈t,Q a=1 ∨ a=0) :
    ∃ f:V≃ₗ[F] V,(∀ x,f x=walk t x) ∧ ∀ x,Q (f x)=Q x := by
  induction t with
  | nil => exact ⟨LinearEquiv.refl F V,fun _=>rfl,fun _=>rfl⟩
  | cons a t ih =>
    obtain ⟨f,fe,p⟩:=ih fun b hb=>h b (List.mem_cons_of_mem a hb)
    have q (x:V):Q (reflect a x)=Q x:=by
      rcases h a (List.mem_cons_self) with h|h
      · exact preserves a h x
      · subst a; rw [refl_apply]
        exact congrArg Q (show x+P (0:V) x • (0:V)=x by simp)
    refine ⟨(reflection a).trans f,fun x=>fe (reflect a x),fun x=>?_⟩
    change Q (f (reflect a x))=Q x
    rw [p,q]

theorem certified_pair (code:Nat) (ok:valid code) (a b c d:V)
    (left:walk (dirs code) a=c) (right:walk (dirs code) b=d) :
    ∃ f:V≃ₗ[F] V,f a=c ∧ f b=d ∧ ∀ x,Q (f x)=Q x := by
  obtain ⟨f,h,p⟩:=linearWalk (dirs code) ok
  exact ⟨f,(h a).trans left,(h b).trans right,p⟩
end Binary57.PairNormal
