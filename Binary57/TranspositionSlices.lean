import Binary57.TranspositionFrame
namespace Binary57.Marks.StarFrame
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000
variable {C:BinaryCode 57} (A:StarFrame C)
def ones:Word 4:=fun _=>1
def edge (x:Word 4):Prop:=0<wt x ∧ wt x≤2
instance (x:Word 4):Decidable (edge x):=inferInstanceAs (Decidable (_ ∧ _))
def mix (a b:F) (x:Word 4):F:=if edge x then a else b
def u4:=Isotropic.unit 4
def der (f:Word 4→F):F:=diff (u4 3) (diff (u4 2) (diff (u4 1) (diff (u4 0) f))) 0
private theorem no_quartic:∀ a b:F,der (mix a b)=0:=by decide +kernel

theorem odd_slice (ev:∀ x:C,2∣wt x.val) (h w:C):
    der (fun x=>heightParity (A.U x+w+h).val)=1:=by
  let f:=fun x:C=>heightParity x.val
  have eq:der (fun x=>f (A.U x+w+h))=diff (A.v 3) (diff (A.v 2) (diff (A.v 1) (diff (A.v 0) f))) (w+h):=by
    simp only [der,u4,diff,map_add,map_zero,zero_add,A.U_unit]; abel_nf
  have q:=fourth_polarization ev (A.v 0) (A.v 1) (A.v 2) (A.v 3) (w+h)
  change der (fun x=>f (A.U x+w+h))=1; rw [eq]; change _=1; rw [q]
  simp only [A.gram]; decide

theorem separate (ev:∀ x:C,2∣wt x.val) (h:C)
    (pr:∀ i,Preserves (fun x:C=>heightParity (x+h).val) (A.v i)) (w:C) (hw:A.inComplement w):
    heightParity (w+h).val≠heightParity (A.U ones+w+h).val:=by
  intro equal; let f:=fun x:C=>heightParity (x+h).val
  let a:=f (A.U (u4 0)+w); let b:=f w
  have rows (x:Word 4):f (A.U x+w)=mix a b x:=by
    rw [A.invariant_slice f pr w hw x]; unfold orbitRep
    by_cases z:wt x=0
    · simp [z,b,mix,edge]
    · by_cases small:wt x≤2
      · simp [z,small,Nat.pos_of_ne_zero z,a,u4,mix,edge]
      · have off:¬edge x:=fun e=>small e.2
        simp only [if_neg z,if_neg small,mix,if_neg off]; exact equal.symm
  have e:=A.odd_slice ev h w
  change der (fun x=>f (A.U x+w))=1 at e; rw [funext rows,no_quartic] at e; exact zero_ne_one e

def modelPair (x y:Word 4):F:=dot (fun i=>link i x) y
theorem U_pair (x y:Word 4):dot (A.U x).val (A.U y).val=modelPair x y:=by
  have bits:Isotropic.eval (Marks.polarMap C) A.U (A.U x)=fun i=>link i x:=by
    funext j; change dot (A.U x).val (A.U (Isotropic.unit 4 j)).val=_; rw [A.U_unit,A.dot_axis]
  exact (dot_comm _ _).trans ((Isotropic.eval_total (Marks.polarMap C) A.U (fun v w=>dot_comm _ _) (A.U x) y).trans (congrArg (fun t=>dot t y) bits))

theorem complement_dot (w:C) (hw:A.inComplement w) (x:Word 4):dot w.val (A.U x).val=0:=by
  have t:=Isotropic.eval_total (polarMap C) A.U (fun v z=>dot_comm _ _) w x
  rw [dot_comm]; change dot (A.U x).val w.val=_ at t; rw [t]
  have zero:Isotropic.eval (polarMap C) A.U w=0:=by
    funext i; change dot w.val (A.U (Isotropic.unit 4 i)).val=0; rw [A.U_unit,hw]
  simp [zero,dot]

theorem complement_add (v w:C) (hv:A.inComplement v) (hw:A.inComplement w):A.inComplement (v+w):=by
  intro i; simp only [Submodule.coe_add,dot_add_left,hv i,hw i,add_zero]

 
private theorem disjoint_edge:∀ x:Word 4,edge x → ∃ y:Word 4,
    edge y ∧ modelPair y x=0 ∧ orbitRep (y+x)=ones:=by decide +kernel

theorem no_mixed_edge (ev:∀ x:C,2∣wt x.val) (h:C)
    (pr:∀ i,Preserves (fun x:C=>heightParity (x+h).val) (A.v i)) (s:Word 4) (small:edge s)
    (w t:C) (hw:A.inComplement w) (ht:A.inComplement t) (pair:dot t.val w.val=1):
    ¬Preserves (fun x:C=>heightParity (x+h).val) (A.U s+w):=by
  intro forbidden; let f:=fun x:C=>heightParity (x+h).val
  obtain ⟨p,ep,ort,rep⟩:=disjoint_edge s small
  have shifted (y:Word 4) (orth:dot (A.U y).val (A.U s).val=0):
      f (A.U (y+s)+(t+w))=f (A.U y+t):=by
    have ip:dot (A.U y+t).val (A.U s+w).val=1:=by
      simp only [Submodule.coe_add,dot_add_left,dot_add_right,orth,A.complement_dot t ht s,
        show dot (A.U y).val w.val=0 from (dot_comm _ _).trans (A.complement_dot w hw y),pair]; ring
    have e:=forbidden (A.U y+t); change f (trans (A.U s+w) (A.U y+t))=f (A.U y+t) at e
    rw [trans,ip,one_smul] at e; rw [map_add]; convert e using 2 <;> abel
  have self:=shifted s (Symplectic.alternating ev _)
  rw [show s+s=0 from (add_eq_zero_iff_eq _ _).mpr rfl,map_zero,zero_add] at self
  have other:=shifted p ((A.U_pair p s).trans ort)
  have same:orbitRep p=orbitRep s:=by
    have v:∀ x:Word 4,edge x → orbitRep x=Isotropic.unit 4 0:=by decide
    exact (v p ep).trans (v s small).symm
  have atT:f (A.U s+t)=f (A.U p+t):=(A.invariant_slice f pr t ht s).trans (same ▸ (A.invariant_slice f pr t ht p).symm)
  have dest:=A.invariant_slice f pr (t+w) (A.complement_add t w ht hw) (p+s)
  rw [rep] at dest
  exact A.separate ev h pr (t+w) (A.complement_add t w ht hw) (self.trans (atT.trans (other.symm.trans dest)))
end Binary57.Marks.StarFrame
