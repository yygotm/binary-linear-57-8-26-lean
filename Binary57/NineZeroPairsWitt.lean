import Binary57.NineZeroWittBasis
import Binary57.NineTwoCut
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

abbrev PairsSpace := Plane × Word 4

def pair2223 (i:Fin 3) (j:Fin 2):Fin 9:=⟨2*i.val+j.val,by omega⟩

theorem pair2223_injective : Function.Injective (fun p:Fin 3×Fin 2=>pair2223 p.1 p.2):=by decide

theorem pair2223_labels : ∀ i j,shapeLabels 3 (pair2223 i j)=i.castLE (by decide):=by decide

theorem triple2223_labels : ∀ i,shapeLabels 3 (right3 i)=3:=by decide

theorem split_index : ∀ i:Fin 9,(∃ a b,i=pair2223 a b)∨(∃ a,i=right3 a):=by decide

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} (H:NineChart D m)

def triple2223 (large:H.kind=3) : Plane →ₗ[F] blockCode H.kind:=
  H.triple right3 (fun i=>by rw [large,triple2223_labels,triple2223_labels])

theorem block_sum2223 (large:H.kind=3) (i:Fin 3):
    H.blockPoint (i.castLE (by decide))=H.point (pair2223 i 0)+H.point (pair2223 i 1) :=by
  unfold blockPoint
  have e (j:Fin 9):shapeLabels H.kind j=i.castLE (by decide) ↔
      j=pair2223 i 0 ∨ j=pair2223 i 1:=by
    rw [large]
    exact (by decide : ∀ (j:Fin 9) (i:Fin 3),shapeLabels 3 j=i.castLE (by decide) ↔
      j=pair2223 i 0 ∨ j=pair2223 i 1) j i
  have ne:pair2223 i 0≠pair2223 i 1:=fun h=>by
    have t:((i,0):Fin 3×Fin 2)=(i,1):=pair2223_injective h
    exact (by decide : (0:Fin 2)≠1) (congrArg Prod.snd t)
  simp only [e,ite_or]
  rw [Finset.sum_congr rfl (fun j _=>show
    (if j=pair2223 i 0 then H.point j else if j=pair2223 i 1 then H.point j else 0)=
    (if j=pair2223 i 0 then H.point j else 0)+(if j=pair2223 i 1 then H.point j else 0) from by
      by_cases a:j=pair2223 i 0
      · have b:j≠pair2223 i 1:=fun x=>ne (a.symm.trans x)
        rw [if_pos a,if_pos a,if_neg b,add_zero]
      · simp [a]),Finset.sum_add_distrib]
  simp

theorem triple_sum2223 (large:H.kind=3):
    H.blockPoint 3=H.point (right3 0)+H.point (right3 1)+H.point (right3 2) :=by
  unfold blockPoint
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [large,shapeLabels,countShape,right3,add_assoc]

structure PairsWitt (H:NineChart D m) (large:H.kind=3) where
  E:PairsSpace≃ₗ[F] Word 6
  form:∀ p w,D.qBase (E (p,w))=Chart.anis p+hyp4 w
  axis:∀ x,E (x,0)=H.E.symm (H.triple2223 large x)

theorem pair_witt (large:H.kind=3) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2):
    Nonempty (H.PairsWitt large) :=by
  let U:Plane→ₗ[F] Word 6:=H.E.symm.toLinearMap.comp (H.triple2223 large)
  have inj:Function.Injective right3:=by decide
  have q (u:Plane):D.qBase (U u)=Chart.anis u:=
    H.triple_form right3 inj _ hk hd ev br u
  obtain ⟨E,a,b,e⟩:=D.anisotropic_split4 hk ev br hr (U (unit 2 0)) (U (unit 2 1))
    ((q _).trans (by decide)) ((q _).trans (by decide))
    ((H.triple_pair right3 inj _ hk hd ev br _ _).trans (by decide))
  refine ⟨⟨E,e,fun x=>?_⟩⟩
  have cases : ∀ x:Plane,x=0∨x=unit 2 0∨x=unit 2 1∨x=unit 2 0+unit 2 1:=by decide
  rcases cases x with rfl|rfl|rfl|rfl
  · change E 0=U 0
    rw [map_zero,map_zero]
  · exact a
  · exact b
  · change E ((unit 2 0,0)+(unit 2 1,0))=U (unit 2 0+unit 2 1)
    rw [map_add,map_add,a,b]

namespace PairsWitt
variable {H} {large:H.kind=3} (J:H.PairsWitt large)

noncomputable def pos (i:Fin 9):PairsSpace:=J.E.symm (H.mark i)

theorem pos_pair (ev:∀ x:C,2∣wt x.val) (i:Fin 9) (p:Plane) (w:Word 4):
    D.quotientPair (H.mark i) (J.E (p,w))=qPair (J.pos i).1 p+wPair (J.pos i).2 w:=by
  have e:=D.anis_split_pair ev J.E J.form (J.pos i).1 p (J.pos i).2 w
  change D.quotientPair (J.E (J.E.symm (H.mark i))) (J.E (p,w))=_ at e
  rwa [J.E.apply_symm_apply] at e

theorem pos_external (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (i:Fin 3) (j:Fin 2):(J.pos (pair2223 i j)).1=0 :=by
  have eq (p:Plane):qPair (J.pos (pair2223 i j)).1 p=0:=by
    have h:=J.pos_pair ev (pair2223 i j) p 0
    rw [J.axis] at h
    have e:D.quotientPair (H.mark (pair2223 i j)) (H.E.symm (H.triple2223 large p))=0:=
      H.triple_orthogonal hr right3 _ _ (fun k=>(by decide : ∀ i j k,pair2223 i j≠right3 k) i j k) p
    have z : ∀ w:Word 4,wPair w 0=0:=by decide
    rw [e,z,add_zero] at h
    exact h.symm
  exact (by decide +kernel : ∀ a:Plane,(∀ b:Plane,qPair a b=0)→a=0) _ eq

theorem pos_internal (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (i:Fin 3):(J.pos (right3 i)).1≠0 :=by
  have pick : ∀ i:Fin 3,∃ p:Plane,tripleLinear right3 p (right3 i)=1:=by decide +kernel
  obtain ⟨p,e⟩:=pick i
  have h:=J.pos_pair ev (right3 i) p 0
  rw [J.axis] at h
  have eq:D.quotientPair (H.mark (right3 i)) (H.E.symm (H.triple2223 large p))=1:=
    (H.point_eval hr (right3 i) (H.triple2223 large p)).trans e
  intro z
  rw [eq,z] at h
  have z0 : ∀ p:Plane,∀ w:Word 4,qPair (0:Plane) p+wPair w 0=0:=by decide +kernel
  exact one_ne_zero (h.trans (z0 _ _))

end PairsWitt
end Binary57.NineZero.NineChart
