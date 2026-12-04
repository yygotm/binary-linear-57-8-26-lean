import Binary57.EightFullRestriction
import Binary57.ResidualMatch
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def blockWord (x:Word 6) (i:Fin 8):F :=
  if h:i.val<2 then x ⟨i.val,by omega⟩
  else if i.val=2 then x 0+x 1
  else if h:i.val<7 then x ⟨i.val-1,by omega⟩
  else x 2+x 3+x 4+x 5

def blockEmbed : Word 6→ₗ[F] Word 8 :=
  ⟨⟨blockWord,by
      intro x y
      funext i
      simp only [blockWord,Pi.add_apply]
      split_ifs <;> ring⟩,by
      intro a x
      funext i
      simp only [blockWord,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      split_ifs <;> ring⟩

def firstThree : Word 8:=fun i=>if i.val<3 then 1 else 0

theorem blockEmbed_inj : Function.Injective blockEmbed :=by
  intro x y h
  have e (i:Fin 6):blockEmbed x (if i.val<2 then i.castLE (by decide) else i.succ.castLE (by decide))=x i:=by
    fin_cases i <;> rfl
  exact funext (fun i=>(e i).symm.trans ((congrFun h _).trans (by fin_cases i <;> rfl)))

theorem block_range (y:Word 8):
    y∈blockEmbed.range ↔ dot firstThree y=0 ∧ dot fullEight y=0 := by
  have one : ∀ x:Word 6,dot firstThree (blockEmbed x)=0 ∧ dot fullEight (blockEmbed x)=0 :=by decide +kernel
  have back : ∀ y:Word 8,dot firstThree y=0 → dot fullEight y=0 →
      blockEmbed ![y 0,y 1,y 3,y 4,y 5,y 6]=y :=by decide +kernel
  constructor
  · rintro ⟨x,rfl⟩
    exact one x
  · rintro ⟨h,k⟩
    exact ⟨![y 0,y 1,y 3,y 4,y 5,y 6], back y h k⟩

theorem permute_dot (e:Equiv.Perm (Fin 8)) (x y:Word 8) :
    dot (Binary57.Cost.permute e x) (Binary57.Cost.permute e y)=dot x y :=
  Equiv.sum_comp e (fun i=>x i*y i)

theorem permute_weight (e:Equiv.Perm (Fin 8)) (x:Word 8):
    wt (Binary57.Cost.permute e x)=wt x := by
  simp only [wt,norm_eq_sum]
  exact Equiv.sum_comp e (fun i=>(x i).val)

theorem standardize_check (a:Word 8) (three:wt a=3):
    ∃ p:Equiv.Perm (Fin 8),Binary57.Cost.permute p a=firstThree := by
  have g:wt firstThree=3:=by decide
  have eqCount (t:F):
      (Finset.univ.filter (fun i=>firstThree i=t)).card=(Finset.univ.filter (fun i=>a i=t)).card := by
    rcases Binary60.Low.bitCases t with rfl|rfl
    · have C (x:Word 8):((Finset.univ.filter (fun i=>x i=0)).card)+wt x=8:=by
        simpa only [wt,hammingNorm,Finset.card_univ,Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin 8))) (fun i=>x i=0)
      have h:=C a
      have k:=C firstThree
      omega
    · have eq (x:Word 8) : (Finset.univ.filter (fun i=>x i=1)).card=wt x:=by
        unfold wt hammingNorm
        congr 1
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact (by decide : ∀ a:F,a=1↔a≠0) _
      rw [eq,eq,g,three]
  obtain ⟨p,h⟩:=Binary57.Cost.match_labels firstThree a eqCount
  exact ⟨p,funext h⟩

theorem choose_coordinates {G H:Type*} [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H] (R P:G→ₗ[F] H)
    (r:Function.Injective R) (p:Function.Injective P) (range:R.range=P.range):
    ∃ E:G≃ₗ[F] G,∀ x,R (E x)=P x := by
  let a:=LinearEquiv.ofInjective R r
  let b:=LinearEquiv.ofInjective P p
  let c:=LinearEquiv.ofEq R.range P.range range
  refine ⟨b.trans (c.symm.trans a.symm),fun x=>?_⟩
  change (a (a.symm (c.symm (b x)))).val=(b x).val
  rw [a.apply_symm_apply]
  rfl

theorem standardize_eval {C:BinaryCode 57} {D:Chart C 6 2}
    (T:ExcessEvaluation D 8) (inj:Function.Injective T.eval)
    (a:Word 8) (three:wt a=3)
    (ranges:∀ y:Word 8,y∈T.eval.range↔dot a y=0 ∧ dot fullEight y=0) :
    ∃ (E:Word 6≃ₗ[F] Word 6) (p:Equiv.Perm (Fin 8)),
      ∀ x:Word 6,Binary57.Cost.permute p (T.eval (E x))=blockEmbed x := by
  obtain ⟨p,h⟩:=standardize_check a three
  let R:Word 6→ₗ[F] Word 8:=(Binary57.Cost.permute p).toLinearMap.comp T.eval
  have hr:Function.Injective R:=(Binary57.Cost.permute p).injective.comp inj
  have range:R.range=blockEmbed.range:=by
    ext y
    obtain ⟨x,rfl⟩:=(Binary57.Cost.permute p).surjective y
    have t : Binary57.Cost.permute p x∈R.range ↔ x∈T.eval.range := by
      constructor
      · rintro ⟨b,h⟩
        exact ⟨b,(Binary57.Cost.permute p).injective h⟩
      · rintro ⟨b,rfl⟩; exact ⟨b,rfl⟩
    have q:dot fullEight (Binary57.Cost.permute p x)=dot fullEight x := permute_dot p fullEight x
    rw [t,ranges,block_range,q,←h,permute_dot]
  obtain ⟨E,law⟩:=choose_coordinates R blockEmbed hr blockEmbed_inj range
  exact ⟨E,p,law⟩

def bForm (x:Word 6):F:=halfBit (blockEmbed x)
def bPair (x y:Word 6):F := dot (blockEmbed x) (blockEmbed y)

theorem bForm_neg : (∑ x:Word 6,sign (bForm x))=8:=by decide +kernel
theorem bPair_nondeg (x:Word 6) (h:∀ y:Word 6,bPair x y=0):x=0 :=
  (by decide +kernel : ∀ x:Word 6,(∀ i:Fin 6,bPair x (unit 6 i)=0)→x=0) x (fun i=>h _)
theorem bForm_add (x y:Word 6):bForm (x+y)=bForm x+bForm y+bPair x y:=by
  have ev (a:blockEmbed.range):2∣wt a.val:=by
    have e:dot fullEight a.val=0:=(block_range _).mp a.property |>.2
    rw [eight_parity,ZMod.natCast_eq_zero_iff] at e
    exact e
  have t:=halfBit_add ev ⟨blockEmbed x,⟨x,rfl⟩⟩ ⟨blockEmbed y,⟨y,rfl⟩⟩
  simpa only [bForm,bPair,map_add,Submodule.coe_add] using t
theorem bPair_comm (x y:Word 6):bPair x y=bPair y x:=dot_comm _ _
theorem bPair_alt : ∀ x:Word 6,bPair x x=0:=by decide +kernel
theorem bPair_left (x y z:Word 6):bPair (x+y) z=bPair x z+bPair y z:=by
  simp only [bPair,map_add,dot_add_left]

end Binary57.EightOdd
