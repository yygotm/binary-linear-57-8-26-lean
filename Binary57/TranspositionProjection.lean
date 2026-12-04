import Binary57.TranspositionSlices
namespace Binary57.Marks.StarFrame
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (A:StarFrame C)

def inverseGram (x:Word 4):Word 4:=fun i=>x i+∑ j,x j
private theorem solves:∀ x:Word 4,∀ i:Fin 4, link i (inverseGram x)=x i:=by decide +kernel
def projection (c:C):Word 4:=inverseGram (fun i=>dot c.val (A.v i).val)
def tail (c:C):C:=c+A.U (A.projection c)
theorem tail_perp (c:C):A.inComplement (A.tail c):=by
  intro i; change dot (c+A.U (A.projection c)).val (A.v i).val=0
  rw [Submodule.coe_add,dot_add_left,A.dot_axis,projection,solves]
  exact (by decide : ∀ x:F,x+x=0) _
theorem packed (c:C):A.U (A.projection c)+A.tail c=c:=by
  change A.U _+(c+A.U _)=c; rw [add_left_comm,show A.U (A.projection c)+A.U (A.projection c)=0 from by apply Subtype.ext; funext j; exact (by decide : ∀ x:F,x+x=0) _,add_zero]
theorem partner (hr:Module.finrank F (radical C)=0) (w:C) (hw:A.inComplement w) (nz:w≠0):
    ∃ t:C,A.inComplement t ∧ dot t.val w.val=1:=by
  have notrad:w∉radical C:=by rw [Submodule.finrank_eq_zero.mp hr]; exact nz
  obtain ⟨x,ne⟩:∃ x:C,dot x.val w.val≠0:=by by_contra! all; exact notrad all
  refine ⟨A.tail x,A.tail_perp _,?_⟩
  have zero:=A.complement_dot w hw (A.projection x)
  change dot (x+A.U _).val w.val=1
  rw [Submodule.coe_add,dot_add_left,show dot (A.U (A.projection x)).val w.val=0 from (dot_comm _ _).trans zero,add_zero]
  exact (Binary60.Low.bitCases _).resolve_left ne

def Q4 (x:Word 4):F:=if edge x then 1 else 0
private theorem q4_add:∀ x y:Word 4,Q4 (x+y)=Q4 x+Q4 y+modelPair x y:=by decide +kernel
theorem q_in_frame (ev:∀ x:C,2∣wt x.val) (x:Word 4):halfBit (A.U x).val=Q4 x:=by
  let l:Word 4→+F:={
    toFun:=fun y=>halfBit (A.U y).val-Q4 y
    map_zero':=by rw [map_zero]; change halfBit (0:Word 57)-Q4 0=0; decide
    map_add':=fun x y=>by rw [map_add,halfBit_add ev,q4_add,A.U_pair]; abel }
  have units (i:Fin 4):l (Isotropic.unit 4 i)=0:=by
    change halfBit (A.U (Isotropic.unit 4 i)).val-Q4 (Isotropic.unit 4 i)=0
    rw [A.U_unit,(in_goods (A.good i)).1,(by decide : ∀ i:Fin 4,Q4 (Isotropic.unit 4 i)=1) i,sub_self]
  have coord (i:Fin 4):l (x i • Isotropic.unit 4 i)=0:=by rcases Binary60.Low.bitCases (x i) with a|a <;> simp [a,units]
  have z:=congrArg l (Isotropic.decompose x)
  rw [map_sum] at z; simp only [coord,Finset.sum_const_zero] at z; exact sub_eq_zero.mp z.symm

theorem mixed_restriction (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0) (h:C)
    (pr:∀ i,Preserves (fun x:C=>heightParity (x+h).val) (A.v i)) (c:C) (good:GoodWord c)
    (pc:Preserves (fun x:C=>heightParity (x+h).val) c) (nz:A.tail c≠0) :
    ¬edge (A.projection c) ∧ halfBit (A.tail c).val=1:=by
  obtain ⟨t,ht,pair⟩:=A.partner hr _ (A.tail_perp c) nz
  have outside:¬edge (A.projection c):=by
    intro small; apply A.no_mixed_edge ev h pr (A.projection c) small _ t (A.tail_perp c) ht pair
    rwa [A.packed]
  have ip:dot (A.U (A.projection c)).val (A.tail c).val=0:=(dot_comm _ _).trans (A.complement_dot _ (A.tail_perp _) _)
  have val:=halfBit_add ev (A.U (A.projection c)) (A.tail c)
  rw [A.packed,good.1,A.q_in_frame ev,show Q4 (A.projection c)=0 from if_neg outside,ip,zero_add,add_zero] at val
  exact ⟨outside,val.symm⟩
end Binary57.Marks.StarFrame
