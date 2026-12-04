import Binary57.NineZeroFourAxis
import Mathlib.Algebra.CharP.Pi
namespace Binary57.NineZero.NineChart.FourWitt
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2350000

def outer4 (i:Fin 5):Fin 9:=i.castLE (by decide)
theorem outer4_range : ∀ i:Fin 9,(∃ j:Fin 5,i=outer4 j)∨(∃ j:Fin 4,i=firstFour1224 j):=by decide

def r4 : Word 4:=unit 4 0
def d4 : Word 4:=unit 4 1
def i4 : Word 4:=unit 4 2
def j4 : Word 4:=unit 4 3

def outerFixed : Finset (Word 4):={r4,i4,i4+r4,j4,j4+r4}
theorem outer_fixed_card : outerFixed.card=5:=by decide

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9}
  {H:NineChart D m} {shape:H.kind=2} (J:H.FourWitt shape)

noncomputable def pos (i:Fin 9):PairsSpace:=J.E.symm (H.mark i)

theorem pos_form (i:Fin 9):D.qBase (H.mark i)=Chart.anis (J.pos i).1+hyp4 (J.pos i).2:=by
  have e:=J.form (J.pos i).1 (J.pos i).2
  change D.qBase (J.E (J.E.symm (H.mark i)))=_ at e
  rwa [J.E.apply_symm_apply] at e

theorem pos_pair (ev:∀ x:C,2∣wt x.val) (i:Fin 9) (p:Plane) (w:Word 4):
    D.quotientPair (H.mark i) (J.E (p,w))=qPair (J.pos i).1 p+wPair (J.pos i).2 w:=by
  have e:=D.anis_split_pair ev J.E J.form (J.pos i).1 p (J.pos i).2 w
  change D.quotientPair (J.E (J.E.symm (H.mark i))) (J.E (p,w))=_ at e
  rwa [J.E.apply_symm_apply] at e

theorem root_coordinate (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) (k:Fin 9):
    (J.pos k).2 1=(theFour k) :=by
  have e:=J.pos_pair ev k 0 r4
  have f:D.quotientPair (H.mark k) (J.E (0,r4))=theFour k:=by
    rw [r4,J.atFour]
    exact H.point_eval hr k (H.blockFour shape)
  rw [f,(by decide : ∀ x:Plane,qPair x 0=0),zero_add,
    (by decide : ∀ x:Word 4,wPair x r4=x 1)] at e
  exact e.symm

theorem outer_first (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) (k:Fin 5):
    (J.pos (outer4 k)).1=0:=by
  have q (p:Plane):qPair (J.pos (outer4 k)).1 p=0:=by
    have e:=J.pos_pair ev (outer4 k) p 0
    rw [J.axis,(by decide : ∀ x:Word 4,wPair x 0=0),add_zero] at e
    exact e.symm.trans (H.triple_orthogonal hr triFour1224 _ _
      (fun i=>(by decide : ∀ j:Fin 5,∀ i:Fin 3,outer4 j≠triFour1224 i) k i) p)
  exact (by decide : ∀ a:Plane,(∀ b:Plane,qPair a b=0)→a=0) _ q

theorem outer_image (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅):
    Finset.univ.image (fun k:Fin 5=>(J.pos (outer4 k)).2)=outerFixed :=by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hp
    have nz:(J.pos (outer4 k)).2≠0:=fun e=>
      H.mark_nz hf hr _ (J.E.symm.map_eq_zero_iff.mp (Prod.ext (J.outer_first ev hr k) e))
    have q:=J.pos_form (outer4 k)
    rw [show D.qBase (H.mark (outer4 k))=0 from H.point_singular hk ev br hr empty _,J.outer_first ev hr,show Chart.anis 0=0 by decide,zero_add] at q
    have r:=J.root_coordinate ev hr (outer4 k)
    rw [(by decide : ∀ k:Fin 5,theFour (outer4 k)=0)] at r
    exact (by decide +kernel : ∀ x:Word 4,x≠0→hyp4 x=0→x 1=0→x∈outerFixed) _ nz q.symm r
  · rw [outer_fixed_card,Finset.card_image_of_injective]
    · decide
    · intro a b eq
      have r:(outer4 a)=(outer4 b):=H.mark_injective hi hr (J.E.symm.injective
        (Prod.ext ((J.outer_first ev hr a).trans (J.outer_first ev hr b).symm) eq))
      exact Fin.ext (congrArg (fun j:Fin 9=>j.val) r)

theorem inner_first_inj (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2):
    Function.Injective (fun k:Fin 4=>(J.pos (firstFour1224 k)).1) :=by
   
  intro a b eq
  change (J.pos (firstFour1224 a)).1=(J.pos (firstFour1224 b)).1 at eq
  have r:∀ p:Plane,tripleLinear triFour1224 p (firstFour1224 a)=
      tripleLinear triFour1224 p (firstFour1224 b):=by
    intro p
    have ra:=J.pos_pair ev (firstFour1224 a) p 0
    have rb:=J.pos_pair ev (firstFour1224 b) p 0
    rw [J.axis,(by decide : ∀ x:Word 4,wPair x 0=0),add_zero] at ra rb
    rw [eq] at ra
    exact ((H.point_eval hr _ (H.threeForFour shape p)).symm.trans ra).trans
      (rb.symm.trans (H.point_eval hr _ (H.threeForFour shape p)))
  exact (by decide +kernel : ∀ a b:Fin 4,(∀ p:Plane,tripleLinear triFour1224 p (firstFour1224 a)=
    tripleLinear triFour1224 p (firstFour1224 b))→a=b) a b r

theorem inner_r (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) (k:Fin 4):
    (J.pos (firstFour1224 k)).2 1=1:=by
  rw [J.root_coordinate ev hr]
  exact (by decide : ∀ k:Fin 4,theFour (firstFour1224 k)=1) k

theorem inner_sum (hr:Module.finrank F (radical C)=2):
    (∑ i:Fin 4,J.pos (firstFour1224 i))=J.pos 0 :=by
  have block0:H.blockPoint 0=H.point 0:=by
    have z (i:Fin 9):shapeLabels H.kind i=0 ↔ i=0:=by rw [shape]; exact (by decide : ∀ i:Fin 9,shapeLabels 2 i=0↔i=0) i
    simp only [blockPoint,z,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have block3:H.blockPoint 3=∑ i:Fin 4,H.point (firstFour1224 i):=by
    unfold blockPoint
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_four]
    simp [shape,shapeLabels,countShape,firstFour1224,add_assoc]
  have k:=H.blockPoint_eq hr 3 0
  rw [block3,block0] at k
  change (∑ i:Fin 4,J.E.symm (H.E.symm (H.point (firstFour1224 i))))=J.E.symm (H.E.symm (H.point 0))
  rw [←map_sum,←map_sum,k]

include J in
theorem external_pair_sum (hr:Module.finrank F (radical C)=2) (k:Fin 2):
    H.point (if k=0 then 1 else 3)+H.point (if k=0 then 2 else 4)=H.point 0:=by
  have z (i:Fin 9):shapeLabels H.kind i=0↔i=0:=by rw [shape]; exact (by decide : ∀ i:Fin 9,shapeLabels 2 i=0↔i=0) i
  have eq:=H.blockPoint_eq hr (if k=0 then 1 else 2) 0
  have block0:H.blockPoint 0=H.point 0:=by
    simp only [blockPoint,z,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [block0] at eq
  unfold blockPoint at eq
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at eq
  fin_cases k <;> simpa [shape,shapeLabels,countShape,add_assoc] using eq

theorem singleton_r (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅):
    (J.pos 0).2=r4 :=by
  have d:∑ k:Fin 5,(J.pos (outer4 k)).2=r4:=by
    have p:=J.outer_image hk ev hf hi br hr empty
    rw [←show (∑ w∈outerFixed,w)=r4 from (by decide)]
    rw [←p,Finset.sum_image]
    intro a _ b _ e
    exact Fin.ext (congrArg (fun j:Fin 9=>j.val) (H.mark_injective hi hr (J.E.symm.injective
      (Prod.ext ((J.outer_first ev hr a).trans (J.outer_first ev hr b).symm) e))))
  have e0:(J.pos 1).2+(J.pos 2).2=(J.pos 0).2:=by
    simpa only [map_add,Prod.snd_add,pos,mark,ite_true,ite_false,show ¬(1:Fin 2)=0 by decide] using congrArg (fun p=>(J.E.symm (H.E.symm p)).2) (J.external_pair_sum hr 0)
  have e1:(J.pos 3).2+(J.pos 4).2=(J.pos 0).2:=by
    simpa only [map_add,Prod.snd_add,pos,mark,ite_true,ite_false,show ¬(1:Fin 2)=0 by decide] using congrArg (fun p=>(J.E.symm (H.E.symm p)).2) (J.external_pair_sum hr 1)
  simp only [Fin.sum_univ_succ] at d
  change (J.pos 0).2+((J.pos 1).2+((J.pos 2).2+((J.pos 3).2+((J.pos 4).2+0))))=r4 at d
  have e:(J.pos 0).2+((J.pos 1).2+((J.pos 2).2+((J.pos 3).2+((J.pos 4).2+0))))=
    (J.pos 0).2+((J.pos 1).2+(J.pos 2).2)+((J.pos 3).2+(J.pos 4).2):=by abel
  rw [e,e0,e1,CharTwo.add_self_eq_zero,zero_add] at d
  exact d

end Binary57.NineZero.NineChart.FourWitt
