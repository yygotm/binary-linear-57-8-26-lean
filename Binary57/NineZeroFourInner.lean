import Binary57.NineZeroFourOuter
import Binary57.HyperbolicSplit4
namespace Binary57.NineZero.NineChart.FourWitt
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def innerPlane (x:Word 4):Plane:=![x 2,x 3]
def hWord (a b:F) (c:Plane):Word 4:=![a,b,c 0,c 1]

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9}
  {H:NineChart D m} {shape:H.kind=2} (J:H.FourWitt shape)

noncomputable def index (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2):Fin 4≃Plane:=
  Equiv.ofBijective (fun k=>(J.pos (firstFour1224 k)).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨J.inner_first_inj ev hr,by decide⟩)

noncomputable def side (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) (w:Plane):Plane:=
  innerPlane (J.pos (firstFour1224 ((J.index ev hr).symm w))).2

theorem inner_rule (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (w:Plane):
    J.pos (firstFour1224 ((J.index ev hr).symm w))=
      (w,hWord (Chart.anis w+Chart.hyper (J.side ev hr w)) 1 (J.side ev hr w)) :=by
  let i:=firstFour1224 ((J.index ev hr).symm w)
  let p:=J.pos i
  have wp:p.1=w:=(J.index ev hr).apply_symm_apply w
  have r:p.2 1=1:=J.inner_r ev hr _
  have s:=J.pos_form i
  rw [show D.qBase (H.mark i)=0 from H.point_singular hk ev br hr empty _] at s
  have v:p.2 0=Chart.anis w+Chart.hyper (J.side ev hr w):=by
    change 0=Chart.anis p.1+(p.2 0*p.2 1+p.2 2*p.2 3) at s
    rw [wp,r,mul_one] at s
    exact (by decide : ∀ a b c:F,0=a+(b+c)→b=a+c) _ _ _ s
  apply Prod.ext wp
  funext j
  fin_cases j
  · exact v
  · exact r
  · rfl
  · rfl

def sideLinear (f:Plane→Plane):Plane→ₗ[F] Plane:=
  pairSpan (f (unit 2 0)+f 0) (f (unit 2 1)+f 0)

theorem side_affine (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (sum:∑ w:Plane,J.side ev hr w=0) (w:Plane):
    J.side ev hr w=J.side ev hr 0+sideLinear (J.side ev hr) w :=by
  let u:Fin 4≃Plane:=Equiv.ofBijective (![0,unit 2 0,unit 2 1,unit 2 0+unit 2 1]:Fin 4→Plane) (by decide)
  rw [←Equiv.sum_comp u (J.side ev hr),Fin.sum_univ_four] at sum
  let f:=J.side ev hr
  change f 0+f (unit 2 0)+f (unit 2 1)+f (unit 2 0+unit 2 1)=0 at sum
  have h : ∀ x:Plane,x=0∨x=unit 2 0∨x=unit 2 1∨x=unit 2 0+unit 2 1:=by decide
  rcases h w with rfl|rfl|rfl|rfl
  · rw [map_zero,add_zero]
  · have eq:sideLinear f (unit 2 0)=f (unit 2 0)+f 0:=by simp [sideLinear,pairSpan,unit]
    rw [eq]
    funext i
    exact (by decide : ∀ a b:F,b=a+(b+a)) _ _
  · have eq:sideLinear f (unit 2 1)=f (unit 2 1)+f 0:=by simp [sideLinear,pairSpan,unit]
    rw [eq]
    funext i
    exact (by decide : ∀ a b:F,b=a+(b+a)) _ _
  · rw [map_add]
    have e0:sideLinear f (unit 2 0)=f (unit 2 0)+f 0:=by simp [sideLinear,pairSpan,unit]
    have e1:sideLinear f (unit 2 1)=f (unit 2 1)+f 0:=by simp [sideLinear,pairSpan,unit]
    rw [e0,e1]
    funext i
    have t:=congrFun sum i
    exact (by decide : ∀ a b c d:F,a+b+c+d=0→d=a+((b+a)+(c+a))) _ _ _ _ t

theorem affine_and_rank (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅):
    let f:=J.side ev hr
    (∀ w,f w=f 0+sideLinear f w) ∧
      symplectic (sideLinear f (unit 2 0)) (sideLinear f (unit 2 1))=0 :=by
  let f:=J.side ev hr
  have e:=Equiv.sum_comp (J.index ev hr).symm (fun i=>J.pos (firstFour1224 i))
  rw [J.inner_sum hr] at e
  change (∑ w:Plane,J.pos (firstFour1224 ((J.index ev hr).symm w)))=J.pos 0 at e
  simp only [J.inner_rule hk ev br hr empty] at e
  rw [show J.pos 0=(0,r4) from Prod.ext (J.outer_first ev hr 0) (J.singleton_r hk ev hf hi br hr empty)] at e
  have l0:∑ w:Plane,f w=0:=by
    let t:PairsSpace→ₗ[F] Plane:=
      (LinearMap.pi (fun i:Fin 2=>LinearMap.proj (⟨i.val+2,by omega⟩:Fin 4))).comp
        (LinearMap.snd F Plane (Word 4))
    have q:=congrArg t e
    rw [map_sum] at q
    exact q
  have la:=J.side_affine ev hr l0
  refine ⟨la,?_⟩
  have last: (∑ w:Plane,Chart.hyper (f w))=0:=by
    let u:PairsSpace→ₗ[F] F:=(LinearMap.proj (0:Fin 4)).comp (LinearMap.snd F Plane (Word 4))
    have eq:=congrArg u e
    rw [map_sum] at eq
    change (∑ w:Plane,(Chart.anis w+Chart.hyper (f w)))=1 at eq
    rw [Finset.sum_add_distrib,show (∑ w:Plane,Chart.anis w)=1 by decide] at eq
    exact add_left_cancel (eq.trans (add_zero _).symm)
  let A:=sideLinear f
  let u:Fin 4≃Plane:=Equiv.ofBijective (![0,unit 2 0,unit 2 1,unit 2 0+unit 2 1]:Fin 4→Plane) (by decide)
  rw [←Equiv.sum_comp u (fun w=>Chart.hyper (f w)),Fin.sum_univ_four] at last
  change Chart.hyper (f 0)+Chart.hyper (f (unit 2 0))+Chart.hyper (f (unit 2 1))+Chart.hyper (f (unit 2 0+unit 2 1))=0 at last
  have l (w:Plane):f w=f 0+A w:=la w
  rw [l (unit 2 0),l (unit 2 1),l (unit 2 0+unit 2 1),map_add] at last
  exact (by decide +kernel : ∀ a b c:Plane,
    Chart.hyper a+Chart.hyper (a+b)+Chart.hyper (a+c)+Chart.hyper (a+(b+c))=0→symplectic b c=0) _ _ _ last

end Binary57.NineZero.NineChart.FourWitt
