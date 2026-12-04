import Binary57.SixRankFourFrame
import Binary57.AxesFrameNormal
import Binary57.NineAux28SingularModels
import Binary57.FamilyThirteen06Close
namespace Binary57.Chart.SixRankFourNonsing
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates PairNormal LocalPrices
open NineQuotient28 AxesFrame NineSing28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2550000

def xy : Word 4≃ₗ[F] (Plane×Plane) where
  toFun w:=(![w 0,w 1],![w 2,w 3])
  invFun p:=![p.1 0,p.1 1,p.2 0,p.2 1]
  left_inv x:=by funext i; fin_cases i <;> rfl
  right_inv p:=by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
  map_add' x y:=by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
  map_smul' a x:=by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

def normal4 (x:Word 4):F:=if x=0 ∨ xy x∈normalFrame then 0 else 1
def normal6 (x:Word 6):F:=hyper (splitFourTwo x).1+normal4 (splitFourTwo x).2
def normalMarks : Finset (Word 6):=
  Finset.univ.filter (fun x=>grid (xy (splitFourTwo x).2) ∧ normal6 x=0)

theorem fixed_model :
    (∀ x:Word 6,FamilyThirteen06.data.form x=normal6 x) ∧
    (∀ x≠0,FamilyThirteen06.data.mass x=FamilyThirteen06.data.geometricHeight normalMarks x):=
  by decide +kernel

theorem no_six_rank_four_nonsing (D:Chart C 6 2) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (m:D.nConst=13) (ns:D.markSum≠0) (s:D.qBase D.markSum=1)
    (T:ExcessEvaluation D 6) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=4)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 6 x):False :=by
  obtain ⟨H⟩:=D.six_rank_four_nonsing hk ev hi br hr empty T Q dim par ns s law
  have ct:=H.grid_frame_count hk ev hf hi br hr empty ns Q par law m
  let S:=ellipticFrame.map H.Q.toEquiv.toEmbedding
  have f:S.filter grid=(ellipticFrame.filter fun w=>grid (H.Q w)).map H.Q.toEquiv.toEmbedding:=by
    ext x
    simp only [S,Finset.mem_filter,Finset.mem_map]
    change ((∃ y∈ellipticFrame,H.Q y=x) ∧ grid x) ↔
      ∃ y,(y∈ellipticFrame ∧ grid (H.Q y)) ∧ H.Q y=x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,h⟩; exact ⟨y,⟨hy,h⟩,rfl⟩
    · rintro ⟨y,⟨hy,h⟩,rfl⟩; exact ⟨⟨y,hy,rfl⟩,h⟩
  have c:(S.filter grid).card=2:=by rw [f,Finset.card_map,ct]
  obtain ⟨A,e,frame⟩:=normal_form H.frame_in_coordinates c
  let B:=xy.trans (A.trans H.Q.symm)
  have bb (w:Word 4):H.Q (B w)=A (xy w):=H.Q.apply_symm_apply _
  have wanted (w:Word 4):ell4 (B w)=normal4 w:=by
    have eq:xy w∈normalFrame ↔ B w∈ellipticFrame:=by
      have l:A (xy w)∈S ↔ xy w∈normalFrame:=by
        change A (xy w)∈ellipticFrame.map H.Q.toEquiv.toEmbedding↔_
        rw [←frame]
        simp
      have r:H.Q (B w)∈S ↔ B w∈ellipticFrame:=by simp [S]
      rwa [bb,l] at r
    have bits:∀ w:Word 4,ell4 w=if w=0∨w∈ellipticFrame then 0 else 1:=by decide +kernel
    rw [bits,normal4]
    exact if_congr (or_congr B.map_eq_zero_iff eq.symm) rfl rfl
  let E:=splitFourTwo.trans (((LinearEquiv.refl F (Word 2)).prodCongr B).trans H.E)
  have quad (x:Word 6):D.qBase (E x)=normal6 x:=by
    change D.qBase (H.E ((splitFourTwo x).1,B (splitFourTwo x).2))=_
    rw [H.form,wanted,normal6]
  have marks (x:Word 6):D.planeMarkMass (E x)=if x∈normalMarks then 1 else 0:=by
    change D.planeMarkMass (H.E ((splitFourTwo x).1,B (splitFourTwo x).2))=_
    rw [H.marks_by_grid hk ev hf hi br hr empty ns Q par law,bb,wanted]
    apply if_congr _ rfl rfl
    rw [normalMarks,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    exact and_congr (e (xy (splitFourTwo x).2)) Iff.rfl
  have f (x:Word 6):D.qBase (E x)=FamilyThirteen06.data.form x:=(quad x).trans (fixed_model.1 x).symm
  obtain ⟨M,eq⟩:=family_mass FamilyThirteen06.data E normalMarks f marks fixed_model.2 hk ev br hr m
  exact FamilyThirteen06.no_model M hk hd ev hf hi br hr empty m top b11 (eq ▸ f)

end Binary57.Chart.SixRankFourNonsing
