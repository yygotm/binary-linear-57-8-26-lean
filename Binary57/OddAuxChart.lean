import Binary57.OddLabelArithmetic
import Binary57.ExcludeEightEven

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def twoChecks (a b y:Word 8):Prop:=dot a y=0∧dot b y=0
instance (a b y:Word 8):Decidable (twoChecks a b y):=by unfold twoChecks; infer_instance
def oddSpace (a b y:Word 8):Prop:=dot firstThree y=0∧dot fullEight y=0∧twoChecks a b y
instance (a b y:Word 8):Decidable (oddSpace a b y):=by unfold oddSpace; infer_instance

structure ModelInput {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 8)
    (L:Submodule F (Word 6)) where
  E:Word 6≃ₗ[F] Word 6
  perm:Equiv.Perm (Fin 8)
  u:Word 6
  v:Word 6
  un:u≠0
  vn:v≠0
  uv:u≠v
  ort:bPair u v=0
  high:bForm u=1∨bForm v=1
  eval:∀ x,Binary57.Cost.permute perm (T.eval (E x))=blockEmbed x
  inside:∀ x,E x∈L↔twoChecks (blockEmbed u) (blockEmbed v) (blockEmbed x)
  form:∀ x,D.qBase (E x)=bForm x+changeForm u v x

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)}

theorem choose_odd_model (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (dim:Module.finrank F L=4) (inj:Function.Injective T.eval)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (a:Word 8) (wa:wt a=3) (range:∀ x:Word 8,x∈T.eval.range↔dot a x=0∧dot fullEight x=0):
    Nonempty (ModelInput T L):=by
  obtain ⟨E,p,u,v,un,vn,uv,ort,hi,e,m,q⟩:=D.aux24_odd_coordinates hk ev br hr T L dim inj par a wa range
  exact ⟨⟨E,p,u,v,un,vn,uv,ort,hi,e,m,q⟩⟩

namespace ModelInput
variable (H:ModelInput T L)

noncomputable def value : L→ₗ[F] Word 8:=
  (Binary57.Cost.permute H.perm).toLinearMap.comp (T.eval.comp L.subtype)

theorem value_mem (x:Word 8):
    x∈H.value.range↔oddSpace (blockEmbed H.u) (blockEmbed H.v) x:=by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,e⟩:=H.E.surjective y.val
    have k:H.value y=blockEmbed z:=by
      change Binary57.Cost.permute H.perm (T.eval y.val)=_
      rw [←e,H.eval]
    rw [k]
    obtain ⟨a,b⟩:dot firstThree (blockEmbed z)=0∧dot fullEight (blockEmbed z)=0:=
      (block_range _).mp ⟨z,rfl⟩
    exact ⟨a,b,(H.inside _).mp (e.symm ▸ y.property)⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨y,rfl⟩:=(block_range _).mpr ⟨a,b⟩
    exact ⟨⟨H.E y,(H.inside _).mpr c⟩,H.eval _⟩

theorem value_weight (x:L):wt (H.value x)=wt (T.eval x.val):=by
  change wt (Binary57.Cost.permute H.perm (T.eval x.val))=wt (T.eval x.val)
  exact permute_weight H.perm (T.eval x.val)

include H in
theorem inside_sign_balance :
    (∑ x:L,sign (D.qBase x.val))=0:=by
  have mu:H.E H.u∈L:=(H.inside _).mpr ⟨bPair_alt _,bPair_comm H.v H.u |>.trans H.ort⟩
  have mv:H.E H.v∈L:=(H.inside _).mpr ⟨H.ort,bPair_alt _⟩
  have cancel (r:Word 6) (mem:H.E r∈L) (one:bForm r=1)
      (pair:∀ z,H.E z∈L→bPair r z=0):
      (∑ x:L,sign (D.qBase x.val))=0:=by
    let w:L:=⟨H.E r,mem⟩
    have law (x:L):D.qBase (x+w).val=D.qBase x.val+1:=by
      obtain ⟨z,e⟩:=H.E.surjective x.val
      have in0:H.E z∈L:=e.symm ▸ x.property
      have in1:H.E (z+r)∈L:=by rw [map_add]; exact L.add_mem in0 mem
      change D.qBase (x.val+H.E r)=D.qBase x.val+1
      have h (z:Word 6) (m:H.E z∈L):D.qBase (H.E z)=bForm z:=by
        have c : bPair H.u z=0∧bPair H.v z=0:=(H.inside z).mp m
        rw [H.form,changeForm,if_pos c,add_zero]
      rw [←e,←map_add,h (z+r) in1,h z in0,bForm_add,one,bPair_comm z r,pair z in0,add_zero]
    have f:=Equiv.sum_comp (Equiv.addRight w) (fun x:L=>sign (D.qBase x.val))
    change (∑ x:L,sign (D.qBase (x+w).val))=_ at f
    have neg : ∀ a:F,sign (a+1)=-sign a:=by decide
    simp only [law,neg,Finset.sum_neg_distrib] at f
    omega
  rcases H.high with h|h
  · exact cancel H.u mu h (fun z p=>((H.inside z).mp p).1)
  · exact cancel H.v mv h (fun z p=>((H.inside z).mp p).2)

end ModelInput
end Binary57.EightOdd
