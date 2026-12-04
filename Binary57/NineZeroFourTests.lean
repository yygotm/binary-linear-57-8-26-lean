import Binary57.NineZeroFourInner
namespace Binary57.NineZero.NineChart.FourWitt
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2350000

def partner (k:Fin 5):Fin 5:=![0,2,1,4,3] k

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9}
  {H:NineChart D m} {shape:H.kind=2} (J:H.FourWitt shape)

theorem outer_inj (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=2):
    Function.Injective (fun k:Fin 5=>(J.pos (outer4 k)).2):=by
  intro a b e
  have t:=H.mark_injective hi hr (J.E.symm.injective
    (Prod.ext ((J.outer_first ev hr a).trans (J.outer_first ev hr b).symm) e))
  exact Fin.ext (congrArg (fun k:Fin 9=>k.val) t)

theorem partner_side (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (k:Fin 5) (kn:k≠0):
    (J.pos (outer4 (partner k))).2=(J.pos (outer4 k)).2+r4 :=by
  have v (b:Fin 2): (J.pos (if b=0 then 1 else 3)).2+(J.pos (if b=0 then 2 else 4)).2=r4:=by
    rw [←J.singleton_r hk ev hf hi br hr empty]
    simpa only [map_add,Prod.snd_add,pos,mark] using
      congrArg (fun x=>(J.E.symm (H.E.symm x)).2) (J.external_pair_sum hr b)
  have a:=v 0
  have b:=v 1
  change (J.pos 1).2+(J.pos 2).2=r4 at a
  change (J.pos 3).2+(J.pos 4).2=r4 at b
  have h : ∀ (a b c:Word 4),a+b=c→b=a+c ∧ a=b+c:=by decide +kernel
  fin_cases k
  · exact (kn rfl).elim
  · exact (h _ _ _ a).1
  · exact (h _ _ _ a).2
  · exact (h _ _ _ b).1
  · exact (h _ _ _ b).2

theorem direction_detected (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (t:Fin 2):
    ∃ w:Plane,sideLinear (J.side ev hr) w t≠0 :=by
  let i:=if t=0 then i4 else j4
  let j:=if t=0 then j4 else i4
  have out (y:Word 4) (hy:y∈outerFixed):∃ k:Fin 5,(J.pos (outer4 k)).2=y:=by
    rw [←J.outer_image hk ev hf hi br hr empty] at hy
    obtain ⟨k,_,h⟩:=Finset.mem_image.mp hy
    exact ⟨k,h⟩
  obtain ⟨a,ha⟩:=out i (by fin_cases t <;> decide)
  obtain ⟨b,hb⟩:=out j (by fin_cases t <;> decide)
  have a0:a≠0:=by
    intro e
    subst a
    have c:=J.singleton_r hk ev hf hi br hr empty
    change (J.pos (outer4 0)).2=r4 at c
    have d:=ha.symm.trans c
    exact (by fin_cases t <;> decide : i≠r4) d
  have ab:a≠b:=fun e=>(by fin_cases t <;> decide : i≠j) (ha.symm.trans ((congrArg (fun k:Fin 5=>(J.pos (outer4 k)).2) e).trans hb))
  have bap:b≠partner a:=by
    intro e
    have c:=J.partner_side hk ev hf hi br hr empty a a0
    rw [←e,hb,ha] at c
    exact (by fin_cases t <;> decide : j≠i+r4) c
  let p:=outer4 a
  let r:=outer4 (partner a)
  have lbl:shapeLabels H.kind p=shapeLabels H.kind r:=by
    rw [shape]
    exact (by decide : ∀ k:Fin 5,shapeLabels 2 (outer4 k)=shapeLabels 2 (outer4 (partner k))) a
  have ne:p≠r:=fun e=>(by decide : ∀ k:Fin 5,k≠0→k≠partner k) a a0 (Fin.ext (congrArg (fun k:Fin 9=>k.val) e))
  let z:=H.E.symm (twoWord H.kind p r lbl)
  let Y:=J.E.symm z
  have ez:J.E (Y.1,Y.2)=z:=J.E.apply_symm_apply z
  have dotz (x:Fin 9):qPair (J.pos x).1 Y.1+wPair (J.pos x).2 Y.2=unit 9 p x+unit 9 r x:=by
    have h:=J.pos_pair ev x Y.1 Y.2
    rw [ez] at h
    exact h.symm.trans (H.twoWord_point hr p r x lbl)
  have input0: (unit 9 p 0+unit 9 r 0:F)=0:=by
    exact (by decide : ∀ a:Fin 5,a≠0→unit 9 (outer4 a) 0+unit 9 (outer4 (partner a)) 0=0) a a0
  have inputA: (unit 9 p p+unit 9 r p:F)=1:=by simp [unit,Pi.single_apply,ne]
  have inputB: (unit 9 p (outer4 b)+unit 9 r (outer4 b):F)=0:=
    (by decide +kernel : ∀ a b:Fin 5,a≠b→b≠partner a→
      unit 9 (outer4 a) (outer4 b)+unit 9 (outer4 (partner a)) (outer4 b)=0) a b ab bap
  have Y0:wPair r4 Y.2=0:=by
    have e:=dotz 0
    rw [input0,J.singleton_r hk ev hf hi br hr empty,
      show (J.pos 0).1=0 from J.outer_first ev hr 0] at e
    rwa [(by decide : ∀ p:Plane,qPair 0 p=0),zero_add] at e
  have Ya:wPair i Y.2=1:=by
    have e:=dotz p
    rw [inputA,show (J.pos p).1=0 from J.outer_first ev hr a,ha,
      (by decide : ∀ p:Plane,qPair 0 p=0),zero_add] at e
    exact e
  have Yb:wPair j Y.2=0:=by
    have e:=dotz (outer4 b)
    rw [inputB,J.outer_first ev hr b,hb,
      (by decide : ∀ p:Plane,qPair 0 p=0),zero_add] at e
    exact e
  have kind: Y.2=hWord (Y.2 0) 0 (if t=0 then unit 2 1 else unit 2 0):=
    (by decide +kernel : ∀ t:Fin 2,∀ y:Word 4,wPair r4 y=0→
      wPair (if t=0 then i4 else j4) y=1→wPair (if t=0 then j4 else i4) y=0→
      y=hWord (y 0) 0 (if t=0 then unit 2 1 else unit 2 0)) t Y.2 Y0 Ya Yb
  have q:=H.twoWord_small hk hd ev br p r ne lbl
  change D.qBase z=1 at q
  rw [←ez,J.form,kind,(by decide : ∀ u:F,∀ t:Fin 2,
    hyp4 (hWord u 0 (if t=0 then unit 2 1 else unit 2 0))=0),add_zero] at q
  have un:Y.1≠0:=fun e=>by rw [e] at q; exact zero_ne_one q
  have proj (w:Plane):qPair w Y.1=(Y.2 0)+(J.side ev hr w) t:=by
    let l:=(J.index ev hr).symm w
    have e:=dotz (firstFour1224 l)
    have in0 : ∀ (a:Fin 5) (l:Fin 4),unit 9 (outer4 a) (firstFour1224 l)+
        unit 9 (outer4 (partner a)) (firstFour1224 l)=0:=by decide +kernel
    change qPair (J.pos (firstFour1224 ((J.index ev hr).symm w))).1 Y.1+
      wPair (J.pos (firstFour1224 ((J.index ev hr).symm w))).2 Y.2=
      unit 9 p (firstFour1224 l)+unit 9 r (firstFour1224 l) at e
    rw [in0 a l,J.inner_rule hk ev br hr empty w,kind] at e
    have r : ∀ t:Fin 2,∀ a b:F,∀ c:Plane,
        wPair (hWord a 1 c) (hWord b 0 (if t=0 then unit 2 1 else unit 2 0))=b+c t:=by decide +kernel
    rw [r] at e
    exact (by decide : ∀ a b:F,a+b=0→a=b) _ _ e
  by_contra! no
  have aff:∀ w,J.side ev hr w=J.side ev hr 0+sideLinear (J.side ev hr) w:=
    (J.affine_and_rank hk ev hf hi br hr empty).1
  have z0:=proj 0
  rw [(by decide : ∀ p:Plane,qPair (0:Plane) p=0)] at z0
  apply un
  have nondeg : ∀ y:Plane,(∀ w:Plane,qPair w y=0)→y=0:=by decide
  apply nondeg
  intro w
  have e:=proj w
  rw [aff w,Pi.add_apply,no,add_zero] at e
  exact e.trans z0.symm

end Binary57.NineZero.NineChart.FourWitt
