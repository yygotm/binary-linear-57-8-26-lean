import Binary57.FourGoodRamsey
import Binary57.GoodTransvections
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57}

 
structure StarFrame (C:BinaryCode 57) where
  v:Fin 4→C
  good:∀ i,v i∈goods C
  gram:∀ i j,dot (v i).val (v j).val=if i=j then 0 else 1

theorem frame_at_ten (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0) (k:10≤(goods C).card):
    Nonempty (StarFrame C):=by
  obtain ⟨T,sub,n,p⟩:=four_good hk hd ev hi hr (goods C) (fun _ h=>in_goods h) k
  let e:Fin 4 ↪ T := (Fin.castLEEmb (show 4≤Fintype.card T by simpa using n)).trans (Fintype.equivFin T).symm.toEmbedding
  refine ⟨⟨fun i=>(e i).val,fun i=>sub (e i).property,fun i j=>?_⟩⟩
  split_ifs with eq
  · subst j; exact Symplectic.alternating ev _
  · exact p _ (e i).property _ (e j).property (fun h=>eq (e.injective (Subtype.ext h)))

namespace StarFrame
variable (A:StarFrame C)

def U:Word 4→ₗ[F] C:=∑ i,(LinearMap.proj i).smulRight (A.v i)
theorem U_unit (i:Fin 4):A.U (Isotropic.unit 4 i)=A.v i:=by
  simp [U,LinearMap.sum_apply,LinearMap.smulRight_apply,Isotropic.unit,Pi.single_apply,ite_smul]

def link (i:Fin 4) (x:Word 4):F:=dot (fun j=>if j=i then 0 else 1) x
def swapBit (i:Fin 4) (x:Word 4):Word 4:=x+(link i x) • Isotropic.unit 4 i
def inComplement (w:C):Prop:=∀ i,dot w.val (A.v i).val=0

theorem dot_axis (x:Word 4) (i:Fin 4): dot (A.U x).val (A.v i).val=link i x:=by
  have bits:Isotropic.eval (Marks.polarMap C) A.U (A.v i)=(fun j:Fin 4=>if j=i then 0 else 1):=by
    funext j; change dot (A.v i).val (A.U (Isotropic.unit 4 j)).val=_
    rw [A.U_unit,A.gram]; by_cases h:i=j
    · subst j; simp
    · rw [if_neg h,if_neg (Ne.symm h)]
  exact (Isotropic.eval_total (Marks.polarMap C) A.U (fun v w=>dot_comm _ _) (A.v i) x).trans (congrArg (fun t=>dot t x) bits)

theorem axis_action (w:C) (hw:A.inComplement w) (x:Word 4) (i:Fin 4):
    trans (A.v i) (A.U x+w)=A.U (swapBit i x)+w:=by
  simp only [trans,Submodule.coe_add,dot_add_left,hw i,A.dot_axis,add_zero,swapBit,map_add,map_smul,A.U_unit]
  abel

def bits (x:Word 4):ℕ:=(x 0).val+2*(x 1).val+4*(x 2).val+8*(x 3).val
def orbitRep (x:Word 4):Word 4:=if wt x=0 then 0 else if wt x≤2 then Isotropic.unit 4 0 else fun _=>1
private def path (x:Word 4):List (Fin 4):=#[[],[],[0,1],[1],[0,2],[2],[1,0,2],[3],[0,3],[3],[1,0,3],[2],[2,0,3],[1],[0],[]][bits x]!
private def walk:List (Fin 4)→Word 4→Word 4
  | [],x=>x
  | i::l,x=>walk l (swapBit i x)

private theorem reaches:∀ x:Word 4,walk (path x) x=orbitRep x:=by decide +kernel

theorem invariant_slice (f:C→F) (pr:∀ i,Preserves f (A.v i)) (w:C) (hw:A.inComplement w) (x:Word 4):
    f (A.U x+w)=f (A.U (orbitRep x)+w):=by
  have along (l:List (Fin 4)) (s:Word 4):f (A.U (walk l s)+w)=f (A.U s+w):=by
    induction l generalizing s with
    | nil=>rfl
    | cons i l ih=>exact (ih _).trans ((congrArg f (A.axis_action w hw s i)).symm.trans (pr i _))
  rw [←reaches x]; exact (along _ _).symm
end StarFrame
end Binary57.Marks
