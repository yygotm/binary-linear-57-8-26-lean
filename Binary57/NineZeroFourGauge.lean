import Binary57.NineZeroFourTests
import Binary57.NineSingularModelOrbit
import Binary57.NineZeroModelGeometry
import Binary57.NineZeroModel2Checks
namespace Binary57.NineZero.FourNormal
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open NineChart NineChart.FourWitt Chart.NineSing28
open Binary57.LocalPrices.EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2550000

def innerFixed (w:Plane):Word 4:=hWord (Chart.anis w+Chart.hyper (w 0 • (1:Plane))) 1 (w 0 • (1:Plane))

def normalFour (x:Word 6):PairsSpace:=
  let a:=wittBits x
  (a.1.2,hWord (a.1.1 0) (a.1.1 1) a.2)

def qFourFixed (x:Word 6):F:=Chart.anis (normalFour x).1+hyp4 (normalFour x).2

def fixedFour : Finset (Word 6):=Finset.univ.filter (fun x=>
  (normalFour x).1=0 ∧ (normalFour x).2∈outerFixed ∨
    (normalFour x).2=innerFixed (normalFour x).1)

def fixedFourMap : Word 6≃ₗ[F] PairsSpace where
  toFun:=normalFour
  invFun:=fun p=>wittBits.symm ((![p.2 0,p.2 1],p.1),innerPlane p.2)
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel
  map_add' :=by decide +kernel
  map_smul' :=by decide +kernel

theorem model_four :
    (∀ x:Word 6,(qFourFixed x).val=M2.data.quad x) ∧
    (∀ x≠0,M2.data.height x=geometricNine qFourFixed fixedFour x):=by decide +kernel

def translate4 (c:Plane) (x:Word 4):Word 4:=
  hWord (x 0+symplectic c (innerPlane x)+x 1*Chart.hyper c) (x 1) (innerPlane x+x 1 • c)

def translateEquiv (c:Plane):Word 4≃ₗ[F] Word 4 where
  toFun:=translate4 c
  invFun:=translate4 c
  left_inv:=(by decide +kernel : ∀ c:Plane,∀ x:Word 4,translate4 c (translate4 c x)=x) c
  right_inv:=(by decide +kernel : ∀ c:Plane,∀ x:Word 4,translate4 c (translate4 c x)=x) c
  map_add':=(by decide +kernel : ∀ c:Plane,∀ x y:Word 4,translate4 c (x+y)=translate4 c x+translate4 c y) c
  map_smul':=(by decide +kernel : ∀ c:Plane,∀ a:F,∀ x:Word 4,translate4 c (a • x)=a • translate4 c x) c

private theorem trans_form : ∀ c:Plane,∀ w:Word 4,hyp4 (translate4 c w)=hyp4 w:=by decide +kernel
private theorem trans_out : ∀ c:Plane,∀ w:Word 4,translate4 c w∈outerFixed↔w∈outerFixed:=by decide +kernel
private theorem trans_inner : ∀ c w:Plane,translate4 c (innerFixed w)=
    hWord (Chart.anis w+Chart.hyper (c+w 0 • (1:Plane))) 1 (c+w 0 • (1:Plane)):=by decide +kernel

private theorem basisEta (η:Plane→ₗ[F] F) (nz:∃ p,η p≠0):
    ∃ A:Plane≃ₗ[F] Plane,∀ p,η (A p)=p 0:=by
  obtain ⟨a,ha⟩:=nz
  have fa:η a=1:=(Binary60.Low.bitCases _).resolve_left ha
  obtain ⟨b,bn,ab⟩:∃ b:Plane,b≠0∧a≠b:=(by decide : ∀ a:Plane,∃ b:Plane,b≠0∧a≠b) a
  have an:a≠0:=fun h=>ha (h ▸ η.map_zero)
  let b':=if η b=0 then b else b+a
  have etaB:η b'=0:=by
    by_cases e:η b=0
    · rw [show b'=b from if_pos e,e]
    · rw [show b'=b+a from if_neg e,map_add,(Binary60.Low.bitCases _).resolve_left e,fa]
      decide
  have bp:b'≠0:=by
    by_cases e:η b=0
    · exact fun z=>bn ((if_pos e).symm.trans z)
    · exact fun z=>ab ((add_eq_zero_iff_eq _ _).mp ((if_neg e).symm.trans z)).symm
  have ab':a≠b':=fun h=>ha ((congrArg η h).trans etaB)
  let P:=pairSpan a b'
  have inj:Function.Injective P:=pairSpan_injective a b' an bp ab'
  let A:=LinearEquiv.ofBijective P ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨A,fun p=>?_⟩
  change η (p 0 • a+p 1 • b')=p 0
  rw [map_add,map_smul,map_smul,fa,etaB,smul_zero,add_zero,smul_eq_mul,mul_one]

theorem no_1224 {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} (H:NineChart D m)
    (shape:H.kind=2) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44):False :=by
  obtain ⟨J⟩:=H.four_witt shape hk hd ev br hr
  let f:=J.side ev hr
  let L:=sideLinear f
  obtain ⟨aff,det⟩:=J.affine_and_rank hk ev hf hi br hr empty
  have found (i:Fin 2):∃ w:Plane,L w i≠0:=J.direction_detected hk hd ev hf hi br hr empty i
  have bitForm (w:Plane):L w=L w 0 • (1:Plane) :=by
    let a:=L (unit 2 0)
    let b:=L (unit 2 1)
    have eq (x:Plane):L x=pairSpan a b x:=by
      have e : ∀ x:Plane,x=x 0 • unit 2 0+x 1 • unit 2 1:=by decide
      conv_lhs => rw [e x]
      rw [map_add,map_smul,map_smul]
      rfl
    obtain ⟨u,hu⟩:=found 0
    obtain ⟨v,hv⟩:=found 1
    rw [eq] at hu hv ⊢
    exact (by decide +kernel : ∀ a b u v:Plane,symplectic a b=0→
      pairSpan a b u 0≠0→pairSpan a b v 1≠0→∀ w:Plane,
      pairSpan a b w=pairSpan a b w 0 • (1:Plane)) a b u v det hu hv w
  let η:Plane→ₗ[F] F:=(LinearMap.proj (0:Fin 2)).comp L
  obtain ⟨A,a⟩:=basisEta η (found 0)
  let P:PairsSpace≃ₗ[F] PairsSpace:=A.prodCongr (translateEquiv (f 0))
  let E:Word 6≃ₗ[F] Word 6:=fixedFourMap.trans (P.trans J.E)
  have q (x:Word 6):D.qBase (E x)=qFourFixed x :=by
    let p:=normalFour x
    change D.qBase (J.E (A p.1,translate4 (f 0) p.2))=Chart.anis p.1+hyp4 p.2
    rw [J.form,trans_form]
    have e: Chart.anis (A p.1)=Chart.anis p.1:=
      (by decide : ∀ a b:Plane,(a=0↔b=0)→Chart.anis a=Chart.anis b) _ _ A.map_eq_zero_iff
    rw [e]
  have member (p:PairsSpace):
      (∃ k:Fin 9,P p=J.pos k) ↔ p.1=0∧p.2∈outerFixed ∨ p.2=innerFixed p.1:=by
    have out:(∃ k:Fin 5,P p=J.pos (outer4 k))↔p.1=0∧p.2∈outerFixed:=by
      constructor
      · rintro ⟨k,e⟩
        refine ⟨A.map_eq_zero_iff.mp ((congrArg Prod.fst e).trans (J.outer_first ev hr k)),?_⟩
        apply (trans_out _ _).mp
        rw [show translate4 (f 0) p.2=(J.pos (outer4 k)).2 from congrArg Prod.snd e,
          ←J.outer_image hk ev hf hi br hr empty]
        exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      · rintro ⟨h,w⟩
        have mem:translate4 (f 0) p.2∈outerFixed:=(trans_out _ _).mpr w
        rw [←J.outer_image hk ev hf hi br hr empty] at mem
        obtain ⟨i,_,e⟩:=Finset.mem_image.mp mem
        refine ⟨i,Prod.ext ?_ e.symm⟩
        change A p.1=(J.pos (outer4 i)).1
        rw [h,map_zero,J.outer_first ev hr]
    have rel (w:Plane):
        P (w,innerFixed w)=J.pos (firstFour1224 ((J.index ev hr).symm (A w))):=by
      rw [J.inner_rule hk ev br hr empty]
      refine Prod.ext (show (P (w,innerFixed w)).1=A w from rfl) ?_
      change translate4 (f 0) (innerFixed w)=hWord
        (Chart.anis (A w)+Chart.hyper (f (A w))) 1 (f (A w))
      have fq:f (A w)=f 0+w 0 • (1:Plane):=by
        have l: L (A w) 0=w 0:=a w
        have e:f (A w)=f 0+L (A w):=aff (A w)
        rw [e,bitForm (A w),l]
      rw [fq,trans_inner]
      have q:Chart.anis (A w)=Chart.anis w:=
        (by decide : ∀ a b:Plane,(a=0↔b=0)→Chart.anis a=Chart.anis b) _ _ A.map_eq_zero_iff
      rw [q]
    have ins:(∃ k:Fin 4,P p=J.pos (firstFour1224 k))↔p.2=innerFixed p.1:=by
      constructor
      · rintro ⟨k,e⟩
        have h: A p.1=(J.index ev hr) k:=congrArg Prod.fst e
        have t:=rel p.1
        rw [h,(J.index ev hr).symm_apply_apply] at t
        exact congrArg Prod.snd (P.injective (e.trans t.symm))
      · intro e
        have pv : p=(p.1,innerFixed p.1):=Prod.ext rfl e
        exact ⟨_,(congrArg P pv).trans (rel p.1)⟩
    rw [←out,←ins]
    constructor
    · rintro ⟨k,e⟩
      rcases outer4_range k with ⟨t,rfl⟩|⟨t,rfl⟩
      · exact Or.inl ⟨t,e⟩
      · exact Or.inr ⟨t,e⟩
    · rintro (⟨t,e⟩|⟨t,e⟩) <;> exact ⟨_,e⟩
  have marks (x:Word 6):D.planeMarkMass (E x)=if x∈fixedFour then 1 else 0:=by
    rw [D.mark_mass_indicator hi hr,marked_image H]
    apply if_congr _ rfl rfl
    simp only [fixedFour,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    have e (i:Fin 9):H.mark i=E x↔P (normalFour x)=J.pos i:=by
      change H.mark i=J.E (P (normalFour x))↔_
      exact ⟨fun h=>(J.E.symm_apply_apply (P (normalFour x))).symm.trans (congrArg J.E.symm h.symm),
        fun h=>(J.E.apply_symm_apply _).symm.trans (congrArg J.E h.symm)⟩
    simp only [e,member]
  obtain ⟨M,qM⟩:=fit_nine_model M2.data E fixedFour qFourFixed q model_four.2 marks model_four.1 hk ev br hr m
  exact no_fixed_nine_zero M ⟨M2.rows,M2.free,M2.zero,M2.allHits,M2.shape,M2.allPrices⟩ M2.bit0
    (Or.inr M2.count4) qM hk hd ev hf hi br hr empty m top

end Binary57.NineZero.FourNormal
