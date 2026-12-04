import Binary57.NineZeroPairsWitt
namespace Binary57.NineZero.PairsAxes
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

abbrev Axes:=Plane×Plane
def A : Plane:=unit 2 0
def B : Plane:=unit 2 1
def G : Axes:=(A,0)
def quad (x:Axes):F:=Chart.anis x.1+Chart.anis x.2

def col0 : Word 4:=![1,1,0,0]
def col1 : Word 4:=![1,0,1,1]
def col2 : Word 4:=![0,0,1,1]
def col3 : Word 4:=![1,1,1,0]
def axesMap : Axes→ₗ[F] Word 4 where
  toFun x:=x.1 0 • col0+x.1 1 • col1+x.2 0 • col2+x.2 1 • col3
  map_add' :=by decide +kernel
  map_smul' :=by decide +kernel
def axesEquiv : Axes≃ₗ[F] Word 4:={
  axesMap with
  invFun:=fun x=>(![wPair x col1,wPair x col0],![wPair x col3,wPair x col2])
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel }

theorem axes_form : ∀ x:Axes,hyp4 (axesEquiv x)=quad x:=by decide +kernel

def reflectionMap (z:Word 4):Word 4→ₗ[F] Word 4 where
  toFun x:=x+wPair x z • z
  map_add' :=by
    intro a b
    have e:wPair (a+b) z=wPair a z+wPair b z:=
      (by decide +kernel : ∀ a b z:Word 4,wPair (a+b) z=wPair a z+wPair b z) _ _ _
    change a+b+wPair (a+b) z • z=(a+wPair a z • z)+(b+wPair b z • z)
    rw [e,add_smul]
    abel
  map_smul' :=by
    intro a b
    have e:wPair (a • b) z=a*wPair b z:=
      (by decide +kernel : ∀ (a:F) (b z:Word 4),wPair (a • b) z=a*wPair b z) _ _ _
    change a • b+wPair (a • b) z • z=a • (b+wPair b z • z)
    rw [e,smul_add,mul_smul]

def reflection (z:Word 4):Word 4≃ₗ[F] Word 4:=
  LinearEquiv.ofLinear (reflectionMap z) (reflectionMap z)
    (LinearMap.ext ((by decide +kernel : ∀ z x:Word 4,reflectionMap z (reflectionMap z x)=x) z))
    (LinearMap.ext ((by decide +kernel : ∀ z x:Word 4,reflectionMap z (reflectionMap z x)=x) z))

theorem reflection_form (z:Word 4) (q:hyp4 z=1) (x:Word 4):
    hyp4 (reflection z x)=hyp4 x:=
  (by decide +kernel : ∀ z:Word 4,hyp4 z=1→∀ x:Word 4,hyp4 (reflectionMap z x)=hyp4 x) z q x

theorem prescribed_axes (g:Word 4) (q:hyp4 g=1):
    ∃ E:Axes≃ₗ[F] Word 4,(∀ x,hyp4 (E x)=quad x) ∧ E G=g :=by
  have orbit : ∀ g:Word 4,hyp4 g=1→∃ b:Bool,∃ z:Word 4,
      (hyp4 z=1∨z=0) ∧ reflectionMap z (if b then col2 else col0)=g:=by decide +kernel
  obtain ⟨b,z,hz,e⟩:=orbit g q
  let S:Axes≃ₗ[F] Axes:=if b then LinearEquiv.prodComm F Plane Plane else LinearEquiv.refl F Axes
  have f (x:Word 4):hyp4 (reflection z x)=hyp4 x:=by
    rcases hz with q0|rfl
    · exact reflection_form z q0 x
    · exact (by decide +kernel : ∀ x:Word 4,hyp4 (reflectionMap 0 x)=hyp4 x) x
  have sq (x:Axes):quad (S x)=quad x:=by
    cases b
    · rfl
    · exact add_comm _ _
  have atG:axesEquiv (S G)=(if b then col2 else col0):=by cases b <;> decide
  refine ⟨S.trans (axesEquiv.trans (reflection z)),fun x=>?_,?_⟩
  · change hyp4 (reflection z (axesEquiv (S x)))=quad x
    rw [f,axes_form,sq]
  · change reflectionMap z (axesEquiv (S G))=g
    rwa [atG]

def endpoint (x g:Word 4):Prop:=x≠0 ∧ x≠g ∧ hyp4 x=0 ∧ hyp4 (x+g)=0

instance (x g:Word 4):Decidable (endpoint x g):=by unfold endpoint; infer_instance

def endpoints (g:Word 4):Finset (Word 4):=Finset.univ.filter (fun x=>endpoint x g)

theorem singular_cap (g:Word 4) (g0:g≠0) (q:hyp4 g=0):(endpoints g).card=4:=
  (by decide +kernel : ∀ g:Word 4,g≠0→hyp4 g=0→(endpoints g).card=4) g g0 q

def outerCond (x:Axes):Prop:=(x.1=B∨x.1=A+B) ∧ x.2≠0
instance (x:Axes):Decidable (outerCond x):=by unfold outerCond; infer_instance
def outer : Finset Axes:=Finset.univ.filter outerCond
theorem outer_iff (x:Axes):x∈outer↔outerCond x:=by simp [outer]
theorem outer_card : outer.card=6:=by decide
theorem outer_law (x:Axes) (h:quad x=0) (p:quad (x+G)=0):x∈outer :=
  (by decide +kernel : ∀ x:Axes,quad x=0→quad (x+G)=0→x∈outer) x h p

theorem axis_nonsing (x:Axes) (q:quad x=1):
    (x.1≠0∧x.2=0) ∨ (x.1=0∧x.2≠0):=
  (by decide +kernel : ∀ x:Axes,quad x=1→(x.1≠0∧x.2=0)∨(x.1=0∧x.2≠0)) x q

end Binary57.NineZero.PairsAxes
