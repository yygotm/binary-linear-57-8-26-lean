import Binary57.Aux24EvenBlockMap
import Binary57.NineAuxiliaryEmbedding
import Binary57.ExcessDualCheck
namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open EightEven ExcessEvaluation
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

abbrev Target := XY×F

def embed : Target→ₗ[F] Word 7 where
  toFun u:= ![fourWord u.1.1 u.2 0,fourWord u.1.1 u.2 1,
    fourWord u.1.1 u.2 2,fourWord u.1.1 u.2 3,u.1.2 0,u.1.2 1,u.1.2 0+u.1.2 1]
  map_add' a b:=by funext j; fin_cases j <;> simp [fourWord,Pi.add_apply] <;> abel
  map_smul' a b:=by funext j; fin_cases j <;> simp [fourWord,Pi.smul_apply,smul_eq_mul] <;> ring

def compact (x:Word 7):Target:=((![x 0+x 3,x 1+x 3],![x 4,x 5]),x 3)
def check : Word 7:= ![0,0,0,0,1,1,1]
theorem embed_inj:Function.Injective embed:=
  Function.LeftInverse.injective (by decide +kernel : ∀ x:Target,compact (embed x)=x)

theorem mem_range : ∀ y:Word 7,y∈embed.range ↔ dot check y=0 ∧ dot (1:Word 7) y=0 :=by
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact (by decide +kernel : ∀ x:Target,dot check (embed x)=0 ∧ dot (1:Word 7) (embed x)=0) _
  · intro h
    exact ⟨compact y,(by decide +kernel : ∀ y:Word 7,dot check y=0 ∧ dot (1:Word 7) y=0→
      embed (compact y)=y) _ h⟩

theorem embed_weight : ∀ p:Target,wt (embed p)=
    (if p.1.1=0 then 4*p.2.val else 2)+(if p.1.2=0 then 0 else 2):=by decide +kernel

theorem embed_half : ∀ p:Target,halfBit (embed p)=anis p.1.1+anis p.1.2:=by decide +kernel

theorem embed_radical :
    ∀ p:Target,(∀ q:Target,dot (embed p) (embed q)=0)↔p.1=0:=by decide +kernel

structure Sites {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 7) where
  P:Word 6→ₗ[F] Target
  sur:Function.Surjective P
  σ:Equiv.Perm (Fin 7)
  eval:∀ x,Binary57.Cost.permute σ (T.eval x)=embed (P x)

variable {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 7)

theorem site_chart (hr:Module.finrank F (radical C)=2)
    (dim:Module.finrank F T.eval.range=5) (even:∀ x,2∣wt (T.eval x)):
    Nonempty (Sites T):=by
  obtain ⟨a,q,l,u⟩:=T.codim_two_check hr (by omega) even
  have p (a:Word 7):wt a+wt (a+1)=7:=
    (by decide +kernel : ∀ a:Word 7,wt a+wt (a+1)=7) a
  have wt₁:wt a=3 ∨ wt (a+1)=3:=by have e:=p a; omega
  have h (a:Word 7) (wt₃:wt a=3) (check0:∀ x,dot a (T.eval x)=0):
      Nonempty (Sites T):=by
    obtain ⟨e,ae⟩:=equal_weight_permutation a check (wt₃.trans (by decide))
    let P0:=Binary57.Cost.permute e
    let P:=P0.toLinearMap.comp T.eval
    have below:P.range≤embed.range:=by
      rintro v ⟨x,rfl⟩
      rw [mem_range]
      change dot check (P0 (T.eval x))=0 ∧ dot (1:Word 7) (P0 (T.eval x))=0
      have z:dot (1:Word 7) (T.eval x)=0:=by
        have e:(wt (T.eval x):F)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (even x)
        simpa only [wt,norm_eq_sum,Nat.cast_sum,dot,Pi.one_apply,one_mul,ZMod.natCast_zmod_val] using e
      have one:P0 1=1:=by funext i; rfl
      rw [←ae,coordinate_permute_dot]
      exact ⟨check0 x,by
        have ee:=coordinate_permute_dot e (1:Word 7) (T.eval x)
        rw [show (Binary57.Cost.permute e) (1:Word 7)=1 from one] at ee
        exact ee.trans z⟩
    have dimE:Module.finrank F embed.range=5:=by
      rw [LinearMap.finrank_range_of_inj embed_inj,Module.finrank_prod,Module.finrank_prod,
        Module.finrank_fin_fun,Module.finrank_self]
    have dimP:Module.finrank F P.range=5:=by
      change Module.finrank F (P0.toLinearMap.comp T.eval).range=5
      rw [LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective P0.toLinearMap P0.injective T.eval.range).finrank_eq.symm.trans dim
    have eq:P.range=embed.range:=Submodule.eq_of_le_of_finrank_eq below (dimP.trans dimE.symm)
    let Q:=LinearEquiv.ofInjective embed embed_inj
    let B:=LinearEquiv.ofEq P.range embed.range eq
    let J:=Q.symm.toLinearMap.comp (B.toLinearMap.comp P.rangeRestrict)
    have eval (x:Word 6):embed (J x)=P0 (T.eval x):=by
      change (Q (Q.symm (B (P.rangeRestrict x)))).val=_
      rw [Q.apply_symm_apply]
      rfl
    have sur:Function.Surjective J:=by
      intro y
      obtain ⟨x,e⟩:embed y∈P.range:=eq.symm ▸ ⟨y,rfl⟩
      exact ⟨x,embed_inj ((eval x).trans e)⟩
    exact ⟨⟨J,sur,e,fun x=>(eval x).symm⟩⟩
  rcases wt₁ with z|z
  · exact h a z q
  · apply h (a+1) z
    intro x
    rw [dot_add_left,q,zero_add]
    have e:(wt (T.eval x):F)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (even x)
    simpa only [wt,norm_eq_sum,Nat.cast_sum,dot,Pi.one_apply,one_mul,ZMod.natCast_zmod_val] using e

namespace Sites
variable {T} (S:Sites T)

def project : Word 6→ₗ[F] XY := (LinearMap.fst F XY F).comp S.P

theorem radical_eq : evaluationRadical T.eval=S.project.ker:=by
  ext x
  rw [mem_evaluationRadical,LinearMap.mem_ker]
  change (∀ y,dot (T.eval x) (T.eval y)=0) ↔ (S.P x).1=0
  rw [←embed_radical]
  constructor
  · intro p y
    obtain ⟨z,rfl⟩:=S.sur y
    rw [←S.eval,←S.eval,coordinate_permute_dot,p]
  · intro p y
    rw [←coordinate_permute_dot S.σ,S.eval,S.eval]
    exact p (S.P y)

include S in
theorem radical_dimension : Module.finrank F (evaluationRadical T.eval)=2:=by
  have sur:Function.Surjective S.project:=by
    intro x
    obtain ⟨y,e⟩:=S.sur (x,0)
    exact ⟨y,congrArg Prod.fst e⟩
  have t:=S.project.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,Module.finrank_fin_fun,
    Module.finrank_fin_fun] at t
  rw [S.radical_eq]
  omega

theorem weight (x:Word 6):wt (T.eval x)=wt (embed (S.P x)):=by
  rw [←S.eval,coordinate_permute_wt]
theorem parity (x:Word 6):halfBit (T.eval x)=anis (S.P x).1.1+anis (S.P x).1.2:=
  (congrArg (fun t:ℕ=>((t/2:ℕ):F)) (S.weight x)).trans (embed_half _)

include S in
theorem radical_zero : ∀ x∈evaluationRadical T.eval,halfBit (T.eval x)=0:=by
  intro x e
  have z:(S.P x).1=0:=LinearMap.mem_ker.mp (S.radical_eq ▸ e)
  rw [S.parity,z]
  decide

end Sites
end Binary57.NineAux24
