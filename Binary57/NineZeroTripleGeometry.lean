import Binary57.NineZeroBlockGeometry
import Binary57.WittQuotientLift
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000


def left3 : Fin 3→Fin 9 := fun i=>⟨i.val+3,by omega⟩
def right3 : Fin 3→Fin 9 := fun i=>⟨i.val+6,by omega⟩
def bottom3 : Fin 3→Fin 9 := fun i=>i.castLE (by decide)

theorem triple_label : ∀ kind:Fin 4, (kind=0 ∨ kind=1)→∀ i:Fin 3,
    shapeLabels kind (left3 i)=2 ∧ shapeLabels kind (right3 i)=3 :=by decide

def tripleLinear (j:Fin 3→Fin 9) : Word 2→ₗ[F] Word 9 :=
  (LinearMap.proj (0:Fin 2)).smulRight (unit 9 (j 0)+unit 9 (j 2))+
  (LinearMap.proj (1:Fin 2)).smulRight (unit 9 (j 1)+unit 9 (j 2))

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} (H:NineChart D m)

def triple (j:Fin 3→Fin 9) (lbl:∀ i,shapeLabels H.kind (j i)=shapeLabels H.kind (j 2)) :
    Word 2→ₗ[F] blockCode H.kind :=
  (tripleLinear j).codRestrict _ (by
    intro x
    change x 0 • (twoWord H.kind (j 0) (j 2) (lbl 0)).val+
      x 1 • (twoWord H.kind (j 1) (j 2) (lbl 1)).val∈blockCode H.kind
    exact (blockCode H.kind).add_mem
      ((blockCode H.kind).smul_mem _ (twoWord H.kind (j 0) (j 2) (lbl 0)).property)
      ((blockCode H.kind).smul_mem _ (twoWord H.kind (j 1) (j 2) (lbl 1)).property))

def tLeft (small:H.kind=0 ∨ H.kind=1) : Word 2→ₗ[F] blockCode H.kind :=
  H.triple left3 fun i=>(triple_label H.kind small i).1.trans (triple_label H.kind small 2).1.symm

def tRight (small:H.kind=0 ∨ H.kind=1) : Word 2→ₗ[F] blockCode H.kind :=
  H.triple right3 fun i=>(triple_label H.kind small i).2.trans (triple_label H.kind small 2).2.symm

private theorem triple_cases : ∀ u:Word 2,u=0 ∨ u=unit 2 0 ∨ u=unit 2 1 ∨
    u=unit 2 0+unit 2 1 :=by decide

theorem triple_form (j:Fin 3→Fin 9) (inj:Function.Injective j)
    (lbl:∀ i,shapeLabels H.kind (j i)=shapeLabels H.kind (j 2))
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (u:Word 2):H.form (H.triple j lbl u)=anis u :=by
  rcases triple_cases u with rfl|rfl|rfl|rfl
  · rw [map_zero]
    simp [form,qBase,halfBit,anis]
  · have e:H.triple j lbl (unit 2 0)=twoWord H.kind (j 0) (j 2) (lbl 0):=by
      apply Subtype.ext
      simp [triple,tripleLinear,twoWord,unit]
    rw [e]
    exact H.twoWord_small hk hd ev br (j 0) (j 2) (fun e=>by have a:=inj e; contradiction) (lbl 0)
  · have e:H.triple j lbl (unit 2 1)=twoWord H.kind (j 1) (j 2) (lbl 1):=by
      apply Subtype.ext
      simp [triple,tripleLinear,twoWord,unit]
    rw [e]
    exact H.twoWord_small hk hd ev br (j 1) (j 2) (fun e=>by have a:=inj e; contradiction) (lbl 1)
  · have eq:H.triple j lbl (unit 2 0+unit 2 1)=
        twoWord H.kind (j 0) (j 1) ((lbl 0).trans (lbl 1).symm):=by
      apply Subtype.ext
      change (1:F) • (unit 9 (j 0)+unit 9 (j 2))+
        (1:F) • (unit 9 (j 1)+unit 9 (j 2))=unit 9 (j 0)+unit 9 (j 1)
      rw [one_smul,one_smul]
      have eq:unit 9 (j 2)+unit 9 (j 2)=0:=by ext i; exact CharTwo.add_self_eq_zero _
      calc
        _=(unit 9 (j 0)+unit 9 (j 1))+(unit 9 (j 2)+unit 9 (j 2)):=by abel
        _=_:=by rw [eq,add_zero]
    rw [eq]
    exact H.twoWord_small hk hd ev br (j 0) (j 1) (fun e=>by have a:=inj e; contradiction)
      ((lbl 0).trans (lbl 1).symm)

theorem triple_pair (j:Fin 3→Fin 9) (inj:Function.Injective j)
    (lbl:∀ i,shapeLabels H.kind (j i)=shapeLabels H.kind (j 2))
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (u v:Word 2):H.pair (H.triple j lbl u) (H.triple j lbl v)=WittCoordinates.symplectic u v :=by
  have b:=H.pair_form ev (H.triple j lbl u) (H.triple j lbl v)
  rw [←map_add,H.triple_form j inj lbl hk hd ev br,H.triple_form j inj lbl hk hd ev br,
    H.triple_form j inj lbl hk hd ev br,WittCoordinates.anis_add] at b
  exact (add_left_cancel b).symm

theorem triple_orthogonal (hr:Module.finrank F (radical C)=2) (j:Fin 3→Fin 9)
    (lbl:∀ i,shapeLabels H.kind (j i)=shapeLabels H.kind (j 2))
    (a:Fin 9) (no:∀ i,a≠j i) (u:Word 2):H.pair (H.point a) (H.triple j lbl u)=0 :=by
  rw [H.point_eval hr]
  change u 0*(unit 9 (j 0) a+unit 9 (j 2) a)+
    u 1*(unit 9 (j 1) a+unit 9 (j 2) a)=0
  simp [unit,Pi.single_apply,no]

theorem bottom_triple_sum (hr:Module.finrank F (radical C)=2) (small:H.kind=0 ∨ H.kind=1):
    H.point (bottom3 0)+H.point (bottom3 1)+H.point (bottom3 2)=0 :=by
  have vals (x:Fin 9):
      (if shapeLabels H.kind x=0 then H.point x else 0) +
      (if shapeLabels H.kind x=1 then H.point x else 0) =
      if x.val<3 then H.point x else 0 :=by
    rcases small with h|h <;> fin_cases x <;> simp [h,shapeLabels,countShape]
  have t:H.blockPoint 0+H.blockPoint 1=0:=by
    rw [H.blockPoint_eq hr 0 1]
    apply Subtype.ext
    funext j; exact CharTwo.add_self_eq_zero _
  unfold blockPoint at t
  rw [←Finset.sum_add_distrib] at t
  simp only [vals,Fin.sum_univ_succ] at t
  simpa [bottom3,add_assoc] using t

end Binary57.NineZero.NineChart
