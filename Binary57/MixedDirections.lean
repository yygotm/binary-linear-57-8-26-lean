import Binary57.TranspositionProjection
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57}
theorem preserves_axis_image (ev:∀ x:C,2∣wt x.val) (f:C→F) (a d:C) (pa:Preserves f a) (pd:Preserves f d):
    Preserves f (trans a d):=by
  rcases Binary60.Low.bitCases (dot d.val a.val) with v|v
  · simpa only [trans,v,zero_smul,add_zero] using pd
  · rw [trans,v,one_smul]; exact preserves_sum ev pd pa v

namespace StarFrame
variable (A:StarFrame C)
theorem transfer_direction (ev:∀ x:C,2∣wt x.val) (f:C→F) (pr:∀ i,Preserves f (A.v i))
    (w:C) (hw:A.inComplement w) (s t:Word 4) (eq:orbitRep s=orbitRep t):
    Preserves f (A.U s+w) → Preserves f (A.U t+w):=by
  classical
  let g (c:C):F:=if Preserves f c then 1 else 0
  have inv (i:Fin 4):Preserves g (A.v i):=by
    intro x; have iff:Preserves f (trans (A.v i) x) ↔ Preserves f x:=by
      constructor
      · intro e; have n:=preserves_axis_image ev f (A.v i) _ (pr i) e; rwa [trans_invol ev] at n
      · exact preserves_axis_image ev f _ _ (pr i)
    simp only [g,iff]
  have val:g (A.U s+w)=g (A.U t+w):=(A.invariant_slice g inv w hw s).trans (eq ▸ (A.invariant_slice g inv w hw t).symm)
  intro yes; by_contra no; simp [g,yes,no] at val

private def missing:Word 4:=![0,1,1,1]
private theorem heavy_rep:∀ x:Word 4,x≠0 → ¬edge x → orbitRep x=ones:=by decide +kernel

theorem mixed_tails_pair (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0) (h:C)
    (pr:∀ i,Preserves (fun x:C=>heightParity (x+h).val) (A.v i)) (c d:C)
    (gc:GoodWord c) (gd:GoodWord d)
    (pc:Preserves (fun x:C=>heightParity (x+h).val) c) (pd:Preserves (fun x:C=>heightParity (x+h).val) d)
    (cx:A.projection c≠0) (dx:A.projection d≠0) (cw:A.tail c≠0) (dw:A.tail d≠0) (distinct:A.tail c≠A.tail d):
    dot (A.tail c).val (A.tail d).val=1:=by
  let f:=fun x:C=>heightParity (x+h).val
  apply (Binary60.Low.bitCases _).resolve_left; intro orth
  have hc:=heavy_rep _ cx (A.mixed_restriction ev hr h pr c gc pc cw).1
  have hd:=heavy_rep _ dx (A.mixed_restriction ev hr h pr d gd pd dw).1
  have C1:Preserves f (A.U ones+A.tail c):=A.transfer_direction ev f pr _ (A.tail_perp c) _ _
    (hc.trans (by decide : orbitRep ones=ones).symm) ((A.packed c).symm ▸ pc)
  have D1:Preserves f (A.U missing+A.tail d):=A.transfer_direction ev f pr _ (A.tail_perp d) _ _
    (hd.trans (by decide : orbitRep missing=ones).symm) ((A.packed d).symm ▸ pd)
  have pair:dot (A.U ones+A.tail c).val (A.U missing+A.tail d).val=1:=by
    simp only [Submodule.coe_add,dot_add_left,dot_add_right,orth,A.U_pair,
      A.complement_dot _ (A.tail_perp c) missing,show dot (A.U ones).val (A.tail d).val=0 from (dot_comm _ _).trans (A.complement_dot _ (A.tail_perp d) ones)]
    decide
  have z:=preserves_sum ev C1 D1 pair
  let w:=A.tail c+A.tail d
  have nw:w≠0:=by intro e; apply distinct; apply Subtype.ext; funext i
                  exact (by decide : ∀ a b:F,a+b=0 → a=b) _ _ (congrFun (congrArg Subtype.val e) i)
  have perp:=A.complement_add _ _ (A.tail_perp c) (A.tail_perp d)
  obtain ⟨t,ht,one⟩:=A.partner hr w perp nw
  apply A.no_mixed_edge ev h pr (ones+missing) (by decide) w t perp ht one
  have eq:A.U (ones+missing)+w=(A.U ones+A.tail c)+(A.U missing+A.tail d):=by rw [map_add]; dsimp only [w]; abel
  rwa [eq]
end StarFrame
end Binary57.Marks
