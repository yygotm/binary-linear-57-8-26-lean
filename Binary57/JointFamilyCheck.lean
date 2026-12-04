import Binary57.JointFitClose
import Binary57.ScalarRechart
import Binary57.ScalarFamilyProfile
import Binary57.ScalarFamilyGeometry
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {r d:ℕ} {A:ScalarFamily r d}

def ModelMatches (I:FamilyIndex A) (n b:Fin 3→ℕ) (e:Option Point) (J:Model):Prop :=
  J.marks=2*A.h+1 ∧ J.chosen=e ∧
    (∀ g,J.size g=n g ∧ 2∣n g) ∧
    (∀ g i,(J.scalar g i).height=A.height i.succ ∧ (J.scalar g i).parity=I.parity A (n g) (b g) i.succ ∧
      (J.scalar g i).charged=true ∧ (J.scalar g i).minimum=0) ∧
    (∀ i,(if J.q i then 1 else 0 : F)=A.bit i.succ) ∧
    (∀ i,J.otherSingular i=true↔∃ k:Point,e=some k ∧ A.form (point i+point k)=0)

instance (I:FamilyIndex A) (n b:Fin 3→ℕ) (e:Option Point) (J:Model) :
    Decidable (ModelMatches I n b e J) := by unfold ModelMatches; infer_instance

def JointOutcome (M:Model):Prop :=
  (∃ C:Certificate,check M C=true) ∨ (∃ i:Point,∀ t∈cuts,admitsQuad M i t=false)

theorem rejected_cut {M:Model} {i:Point}
    (no:(cuts.all fun t=> !(admitsQuad M i t))=true) :
    JointOutcome M := by
  right
  refine ⟨i,fun t h=>?_⟩
  have l:=List.all_eq_true.mp no t h
  cases e:admitsQuad M i t <;> simp [e] at l ⊢

variable {C:BinaryCode 57} {D:Chart C 6 2}

theorem unrealized_joint (M:MassModel D A.mass) (V:A.Valid) (I:FamilyIndex A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=2*A.h+1) (big:D.nConst=13 ∨ D.nConst=15)
    (cap:∀ x:C,wt x.val≤44) (b11:11≤Binary60.lines C Finset.univ)
    (q:∀ x:Word 6,D.qBase (M.coord x)=A.form x)
    (perm:Equiv.Perm (Fin 3)) (n b:Fin 3→ℕ)
    (size:∀ g,(D.group (dotHom (threeDirections (perm g)))).card=n g)
    (P:∀ g,Fit M (A.slice V) A.side (threeDirections (perm g)))
    (bits:∀ g i,((P g).half (point i):F).val=I.parity A (n g) (b g) i.succ)
    (e:Option Point)
    (selected:∀ i:Point,(∃ u:Word 2,D.ht (M.coord (point i)) u=4)→e.isSome=true)
    (hit:∀ i:Point,e=some i→∃ u:Word 2,D.ht (M.coord (point i)) u=4)
    (J:Model) (fit:ModelMatches I n b e J) (out:JointOutcome J) : False := by
  obtain ⟨R,dual⟩:=dual_basis perm
  let D':=rechart D R
  let M':MassModel D' A.mass:=rechart_model D M R
  obtain ⟨jm,je,js,rows,jq,jother⟩:=fit
  have n':D'.nConst=J.marks:=(rechart_nConst D R).trans (m.trans jm.symm)
  have modelq (x:Word 6):D'.qBase (M'.coord x)=A.form x:=
    (rechart_qBase D R (M.coord x)).trans (q x)
  have ptq (i:Point):D'.qBase (M'.coord (point i))=A.bit i.succ:=by
    rw [modelq,ScalarFamily.form,show (⟨idx (point i),index_lt _⟩:Fin 64)=i.succ from Fin.ext (pointIndex i)]
  have two : J.marks=13 ∨ J.marks=15:=by
    rw [←n',show D'.nConst=D.nConst from rechart_nConst D R]
    exact big
  let K:ChartMatches M' J :=
    ⟨n',two,fun g i=>by rw [(rows g i).1,A.mass_point],
      fun g i=>(rows g i).2.2.1,fun g i=>(rows g i).2.2.2,
      fun i=>(jq i).trans (ptq i).symm,
      fun g=>(js g).1.trans ((congrArg Finset.card (rechart_sizes D R perm dual g)).trans (size g)).symm,
      fun g=>(js g).1.symm ▸ (js g).2⟩
  let T (g:Fin 3):Fit M' (A.slice V) A.side (threeDirections g):=
    rechart_fit D M R perm dual g (P g)
  have p' (g:Fin 3) (i:Point):((T g).half (point i):F).val=(J.scalar g i).parity:=
    (bits g i).trans (rows g i).2.1.symm
  have s' (i:Point) (h:∃ u:Word 2,D'.ht (M'.coord (point i)) u=4):J.chosen.isSome=true:=by
    rw [je]
    obtain ⟨u,hu⟩:=h
    exact selected i ⟨R u,hu⟩
  have t' (i:Point) (h:J.chosen=some i):∃ u:Word 2,D'.ht (M'.coord (point i)) u=4:=by
    obtain ⟨u,hu⟩:=hit i (je.symm.trans h)
    obtain ⟨w,rfl⟩:=R.surjective u
    exact ⟨w,hu⟩
  have sq (i:Point):J.otherSingular i=true ↔
      ∃ k:Point,J.chosen=some k ∧ D'.qBase (M'.coord (point i)+M'.coord (point k))=0 := by
    rw [jother,je]
    have l (k:Point):
        D'.qBase (M'.coord (point i)+M'.coord (point k))=A.form (point i+point k):=by
      rw [←map_add,modelq]
    simp only [l]
  rcases out with ⟨cert,check⟩|⟨i,no⟩
  · exact fit_impossible M' J K cert check hk hd ev hf hi br hr empty cap b11 (A.slice V) A.side T p' s' t' sq
  · obtain ⟨H,E,h,mem,yes⟩:=height_at M' J K hk hd ev hf hi br hr empty cap s' t' i
    have r:=no _ mem
    rw [yes] at r
    exact Bool.false_ne_true r.symm

end Binary57.LocalPrices
