import Binary57.NineZeroPairsOuter
namespace Binary57.NineZero.NineChart.PairsWitt
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates PairsAxes
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9}
  {H:NineChart D m} {large:H.kind=3} (J:H.PairsWitt large)

def axisPair (a b:Axes):F:=symplectic a.1 b.1+symplectic a.2 b.2

theorem axes_pair (E:Axes≃ₗ[F] Word 4) (form:∀ x,hyp4 (E x)=quad x) (a b:Axes):
    wPair (E a) (E b)=axisPair a b:=by
  have x : ∀ a b:Word 4,wPair a b=hyp4 (a+b)+hyp4 a+hyp4 b:=by decide +kernel
  rw [x,←map_add,form,form,form]
  exact (by decide +kernel : ∀ a b:Axes,quad (a+b)+quad a+quad b=axisPair a b) a b

noncomputable def extCoord (E:Axes≃ₗ[F] Word 4) (i:Fin 3) (j:Fin 2):Axes:=
  E.symm (J.pos (pair2223 i j)).2

noncomputable def intCoord (E:Axes≃ₗ[F] Word 4) (i:Fin 3):Axes:=
  E.symm (J.pos (right3 i)).2

theorem ext_second_same (E:Axes≃ₗ[F] Word 4) (g:E PairsAxes.G=J.g)
    (hr:Module.finrank F (radical C)=2) (i:Fin 3) (j:Fin 2):
    (J.extCoord E i j).2=(J.extCoord E i 0).2:=by
  fin_cases j
  · rfl
  · have e:=congrArg (fun q=>(E.symm q).2) (J.secant_shift hr i 0)
    change (E.symm ((J.pos (pair2223 i 0)).2+J.g)).2=(J.extCoord E i 1).2 at e
    rw [map_add,←g,E.symm_apply_apply,Prod.snd_add] at e
    exact (add_zero _).symm.trans e |>.symm

private theorem fibers_outer :
    ∀ (x y:Plane), (x=PairsAxes.B∨x=PairsAxes.A+PairsAxes.B) →
      (y=PairsAxes.B∨y=PairsAxes.A+PairsAxes.B) →
      x=y ∨ x=y+PairsAxes.A:=by decide +kernel

theorem ext_second_bij (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (E:Axes≃ₗ[F] Word 4) (form:∀ x,hyp4 (E x)=quad x) (g:E PairsAxes.G=J.g):
    (∀ i j,(J.extCoord E i 0).2=(J.extCoord E j 0).2→i=j) ∧
    ∀ d:Plane,d≠0→∃ i,(J.extCoord E i 0).2=d:=by
  have o:=J.axes_outer hk ev hi br hr empty E form g
  have mem (i:Fin 3) (j:Fin 2):J.extCoord E i j∈outer:=by
    rw [←o]
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  have inj:Function.Injective (fun ij:Fin 3×Fin 2=>J.extCoord E ij.1 ij.2):=
    E.symm.injective.comp (J.external_inj ev hi hr)
  refine ⟨fun i j h=>?_,fun d dn=>?_⟩
  · have l:=((outer_iff _).mp (mem i 0)).1
    have r:=((outer_iff _).mp (mem j 0)).1
    rcases fibers_outer _ _ l r with l|r
    · have p:J.extCoord E i 0=J.extCoord E j 0:=@Prod.ext Plane Plane _ _ l h
      have v:((i,0):Fin 3×Fin 2)=(j,0):=@inj (i,0) (j,0) p
      exact congrArg (Prod.fst : Fin 3×Fin 2→Fin 3) v
    · have u:J.extCoord E j 0+PairsAxes.G=J.extCoord E j 1:=by
        apply E.injective
        change E (J.extCoord E j 0+PairsAxes.G)=E (J.extCoord E j 1)
        rw [map_add,g]
        simp only [extCoord,LinearEquiv.apply_symm_apply]
        change (J.pos (pair2223 j 0)).2+J.g=(J.pos (pair2223 j 1)).2
        exact J.secant_shift hr j 0
      have j0:J.extCoord E i 0=J.extCoord E j 0+PairsAxes.G:=
        Prod.ext r (h.trans (add_zero _).symm)
      have v:((i,0):Fin 3×Fin 2)=(j,1):=@inj (i,0) (j,1) (j0.trans u)
      exact congrArg (Prod.fst : Fin 3×Fin 2→Fin 3) v
  · have z:(PairsAxes.B,d)∈outer:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl,dn⟩
    rw [←o] at z
    obtain ⟨⟨i,j⟩,_,e⟩:=Finset.mem_image.mp z
    exact ⟨i,(J.ext_second_same E g hr i j).symm.trans (congrArg Prod.snd e)⟩

theorem ext_test (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (E:Axes≃ₗ[F] Word 4) (form:∀ x,hyp4 (E x)=quad x) (g:E PairsAxes.G=J.g) (d:Plane) (dn:d≠0):
    ∃ u:Plane,u≠0 ∧ ∀ j:Fin 3,symplectic (J.pos (right3 j)).1 u=
      axisPair (J.intCoord E j) (PairsAxes.A,d) :=by
  have bij:=J.ext_second_bij hk ev hi br hr empty E form g
  obtain ⟨i,ie⟩:=bij.2 d dn
  let l:=pair2223 i 0
  let r:=pair2223 i 1
  have hlr:l≠r:=fun q=>by
    have e:((i,0):Fin 3×Fin 2)=(i,1):=pair2223_injective q
    exact (by decide : (0:Fin 2)≠1) (congrArg Prod.snd e)
  have lbl:shapeLabels H.kind l=shapeLabels H.kind r:=by
    rw [large]; exact (pair2223_labels i 0).trans (pair2223_labels i 1).symm
  let x:=H.E.symm (twoWord H.kind l r lbl)
  let Y:=J.E.symm x
  let y:=E.symm Y.2
  have eqX:J.E (Y.1,E y)=x:=by
    change J.E ((J.E.symm x).1,E (E.symm (J.E.symm x).2))=x
    rw [E.apply_symm_apply,Prod.eta,J.E.apply_symm_apply]
  have px (z:Fin 9):qPair (J.pos z).1 Y.1+
      wPair (J.pos z).2 (E y)=unit 9 l z+unit 9 r z:=by
    have e:=J.pos_pair ev z Y.1 (E y)
    rw [eqX] at e
    exact e.symm.trans (H.twoWord_point hr l r z lbl)
  have xy (z:Fin 9):wPair (J.pos z).2 (E y)=axisPair (E.symm (J.pos z).2) y:=by
    rw [←axes_pair E form,show E (E.symm (J.pos z).2)=(J.pos z).2 from E.apply_symm_apply _]
  have o:=J.axes_outer hk ev hi br hr empty E form g
  have all (a:Axes) (ha:a∈outer):axisPair a y=axisPair a (PairsAxes.A,d):=by
    rw [←o] at ha
    obtain ⟨⟨k,j⟩,_,e⟩:=Finset.mem_image.mp ha
    have ka: (J.extCoord E k j)=a:=e
    have x0:=px (pair2223 k j)
    rw [J.pos_external ev hr,xy] at x0
    change qPair (0:Plane) Y.1+axisPair (J.extCoord E k j) y=_ at x0
    rw [(by decide : ∀ v:Plane,qPair (0:Plane) v=0),zero_add,ka] at x0
    rw [x0]
    have L:∀ a:Axes,outerCond a→∀ d:Plane,d≠0→axisPair a (PairsAxes.A,d)=(if a.2=d then 1 else 0):=by decide +kernel
    have ma:a∈outer:=by rw [←o]; exact Finset.mem_image.mpr ⟨(k,j),Finset.mem_univ _,e⟩
    rw [L a ((outer_iff _).mp ma) d dn,←ka,J.ext_second_same E g hr,←ie]
    have iff:(J.extCoord E k 0).2=(J.extCoord E i 0).2↔k=i:=⟨bij.1 k i,fun h=>congrArg (fun k:Fin 3=>(J.extCoord E k 0).2) h⟩
    rw [if_congr iff rfl rfl]
    subst l
    subst r
    exact (by decide +kernel : ∀ i k:Fin 3,∀ j:Fin 2,
      unit 9 (pair2223 i 0) (pair2223 k j)+unit 9 (pair2223 i 1) (pair2223 k j)=(if k=i then 1 else 0)) i k j
  have fy : y=(PairsAxes.A,d):=
    (by decide +kernel : ∀ y z:Axes,(∀ a:Axes,outerCond a→axisPair a y=axisPair a z)→y=z) _ _ (fun x h=>all x ((outer_iff _).mpr h))
  have q:=H.twoWord_small hk hd ev br l r hlr lbl
  change D.qBase x=1 at q
  rw [←eqX,J.form,form,fy] at q
  have q0:quad (PairsAxes.A,d)=0:=(by decide : ∀ d:Plane,d≠0→quad (PairsAxes.A,d)=0) d dn
  rw [q0,add_zero] at q
  refine ⟨Y.1,fun h=>by rw [h] at q; exact zero_ne_one q,fun j=>?_⟩
  have f:=px (right3 j)
  rw [xy,fy] at f
  have e : ∀ i j:Fin 3,unit 9 (pair2223 i 0) (right3 j)+unit 9 (pair2223 i 1) (right3 j)=0:=by decide
  change qPair (J.pos (right3 j)).1 Y.1+axisPair (J.intCoord E j) (PairsAxes.A,d)=
    unit 9 (pair2223 i 0) (right3 j)+unit 9 (pair2223 i 1) (right3 j) at f
  rw [e] at f
  rw [show ∀ a b:Plane,qPair a b=symplectic a b by decide +kernel] at f
  exact (by decide : ∀ a b:F,a+b=0→a=b) _ _ f

end Binary57.NineZero.NineChart.PairsWitt
