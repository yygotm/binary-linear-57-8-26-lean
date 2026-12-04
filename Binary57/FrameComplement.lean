import Binary57.MixedDirections
import Binary57.QuadraticEquiv
namespace Binary57.Marks.StarFrame
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57} (A:StarFrame C)
def W:Submodule F C:=(Isotropic.eval (Marks.polarMap C) A.U).ker
theorem mem_W (w:C):w∈A.W ↔ A.inComplement w:=by
  change (Isotropic.eval (Marks.polarMap C) A.U w=0) ↔ _
  have atI (i:Fin 4):Isotropic.eval (Marks.polarMap C) A.U w i=dot w.val (A.v i).val:=by
    change dot w.val (A.U (Isotropic.unit 4 i)).val=_; rw [A.U_unit]
  constructor
  · intro e i; exact (atI i).symm.trans (congrFun e i)
  · intro e; funext i; exact (atI i).trans (e i)

theorem projection_pack (x:Word 4) (w:C) (hw:A.inComplement w):A.projection (A.U x+w)=x:=by
  change inverseGram (fun i=>dot (A.U x+w).val (A.v i).val)=x
  have b:(fun i=>dot (A.U x+w).val (A.v i).val)=fun i=>link i x:=by
    funext i; rw [Submodule.coe_add,dot_add_left,A.dot_axis,hw i,add_zero]
  rw [b]; exact (by decide +kernel : ∀ z:Word 4,inverseGram (fun i=>link i z)=z) x

def splitEquiv:Word 4×A.W ≃ C where
  toFun z:=A.U z.1+z.2.val
  invFun c:=(A.projection c,⟨A.tail c,(A.mem_W _).mpr (A.tail_perp c)⟩)
  left_inv z:=by
    obtain ⟨x,w⟩:=z; apply Prod.ext
    · exact A.projection_pack x _ ((A.mem_W _).mp w.property)
    · apply Subtype.ext
      change A.U x+w.val+A.U (A.projection (A.U x+w.val))=w.val
      rw [A.projection_pack x _ ((A.mem_W _).mp w.property),add_right_comm]
      have twice:A.U x+A.U x=0:=by apply Subtype.ext; funext i;exact (by decide : ∀ t:F,t+t=0) _
      rw [twice,zero_add]
  right_inv:=A.packed

theorem W_dimension (hk:rank C=8):Module.finrank F A.W=4:=by
  have c:=Fintype.card_congr A.splitEquiv
  rw [Fintype.card_prod,show Fintype.card (Word 4)=16 by decide,card8 hk,Module.card_eq_pow_finrank (K:=F)] at c
  change 16*2^Module.finrank F A.W=256 at c
  have ub:Module.finrank F A.W≤8:=(Submodule.finrank_le A.W).trans hk.le
  interval_cases Module.finrank F A.W <;> first | (norm_num at c; done) | rfl

theorem W_gauss (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ell:delta C=120):
    (∑ w:A.W,sign (halfBit w.val.val))=4:=by
  have atP (x:Word 4) (w:A.W):sign (halfBit (A.U x+w.val).val)=sign (Q4 x)*sign (halfBit w.val.val):=by
    have ip:dot (A.U x).val w.val.val=0:=(dot_comm _ _).trans (A.complement_dot _ ((A.mem_W _).mp w.property) x)
    rw [halfBit_add ev,A.q_in_frame ev,ip,add_zero,sign_add]
  have s:=Equiv.sum_comp A.splitEquiv (fun c:C=>sign (halfBit c.val))
  rw [Fintype.sum_prod_type] at s
  change (∑ x:Word 4,∑ w:A.W,sign (halfBit (A.U x+w.val).val))=_ at s
  simp only [atP,←Finset.mul_sum,←Finset.sum_mul] at s
  rw [show (∑ x:Word 4,sign (Q4 x))= -4 by decide +kernel,code_sign hk ev,ell] at s; omega

def WP:DualPair A.W:=restrictPair (Marks.polarMap C) A.W
theorem W_nondeg (hr:Module.finrank F (radical C)=0):Function.Injective A.WP:=by
  intro a b eq; by_contra ne
  let w:A.W:=a-b
  have nz:w.val≠0:=fun e=>ne (sub_eq_zero.mp (show a-b=0 from Subtype.ext e))
  obtain ⟨t,perp,p⟩:=A.partner hr _ ((A.mem_W _).mp w.property) nz
  let T:A.W:=⟨t,(A.mem_W _).mpr perp⟩
  have zero:A.WP w=0:=(map_sub A.WP a b).trans (sub_eq_zero.mpr eq)
  exact one_ne_zero (p.symm.trans (DFunLike.congr_fun zero T))

def anisPair (x:Word 4):F:=(if x 0=0 ∧ x 1=0 then 0 else 1)+(if x 2=0 ∧ x 3=0 then 0 else 1)
theorem anis_add_public:∀ x y:Word 4,anisPair (x+y)=anisPair x+anisPair y+stdPair 2 0 x y:=by decide +kernel

theorem W_coordinates (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0) (ell:delta C=120):
    ∃ e:Word 4 ≃ₗ[F] A.W,∀ x,halfBit (e x).val.val=anisPair x := by
  obtain ⟨j,form⟩:=standard_exists 2 _ A.WP (fun x=>alternating ev x.val)
    (fun x y=>dot_comm _ _) (A.W_nondeg hr) (A.W_dimension hk)
  let B:DualPair (Word 4):=j.toLinearMap.dualMap.comp (A.WP.comp j.toLinearMap)
  have pair (x y:Word 4):B x y=stdPair 2 0 x y:=form x y
  have inj:Function.Injective B:=fun x y eq=>j.injective (A.W_nondeg hr ((LinearMap.dualMap_injective_of_surjective (f:=j.toLinearMap) j.surjective) eq))
  let Q:=fun x:Word 4=>halfBit (j x).val.val
  have qadd (x y:Word 4):Q (x+y)=Q x+Q y+B x y:=by
    change halfBit (j (x+y)).val.val=_; rw [map_add]; change halfBit ((j x).val+(j y).val).val=_
    rw [halfBit_add ev]; exact congrArg (Q x+Q y+·) (dot_comm _ _)
  have sg:(∑ x:Word 4,sign (Q x))=4:=(Equiv.sum_comp j.toEquiv (fun w:A.W=>sign (halfBit w.val.val))).trans (A.W_gauss hk ev ell)
  have ss:(∑ x:Word 4,sign (anisPair x))=4:=by decide +kernel
  obtain ⟨t,law⟩:=refinement_equiv B (fun x=>alternating ev (j x).val) (fun x y=>dot_comm _ _) inj Q anisPair
    (by simp [Q,halfBit]) (by decide) qadd (fun x y=>(anis_add_public x y).trans (by rw [pair])) (ss.trans sg.symm) (by rw [sg];decide)
  exact ⟨t.trans j,law⟩
end Binary57.Marks.StarFrame
