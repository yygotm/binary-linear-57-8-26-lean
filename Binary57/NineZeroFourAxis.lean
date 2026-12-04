import Binary57.NineZeroPairsAxes
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates PairsAxes
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2250000

def firstFour1224 (i:Fin 4):Fin 9:=⟨5+i.val,by omega⟩
def triFour1224 (i:Fin 3):Fin 9:=firstFour1224 (i.castLE (by decide))
def theFour : Word 9:=fun (i:Fin 9)=>if (5:ℕ) ≤ i.val then (1:F) else 0

private theorem four_labels : ∀ i:Fin 4,shapeLabels 2 (firstFour1224 i)=3:=by decide
private theorem tri_inj : Function.Injective triFour1224:=by decide

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} (H:NineChart D m)
  (shape:H.kind=2)

def blockFour : blockCode H.kind :=
  ⟨theFour,by
    intro i j
    change blockCount H.kind i theFour=blockCount H.kind j theFour
    rw [shape]
    exact (by decide : ∀ i j:Fin 4,blockCount 2 i theFour=blockCount 2 j theFour) i j⟩

def threeForFour : Plane→ₗ[F] blockCode H.kind:=
  H.triple triFour1224 (fun i=>by rw [shape]; exact (four_labels _).trans (four_labels _).symm)

private theorem four_pair_small (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112):
    ∀ a:Plane,a≠0→H.form (H.threeForFour shape a+H.blockFour shape)=1 :=by
  have l : ∀ a:Plane,a≠0→wt (tripleLinear triFour1224 a+theFour)=2:=by decide +kernel
  intro a az
  have e:=l a az
  apply H.form_small hk hd ev br _ _ (by change wt (tripleLinear triFour1224 a+theFour)≤2; omega)
  intro e0
  have z:=congrArg (fun x:blockCode H.kind=>wt x.val) e0
  change wt (tripleLinear triFour1224 a+theFour)=wt (0:Word 9) at z
  rw [show wt (0:Word 9)=0 by decide] at z
  omega

theorem q_four (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112):
    H.form (H.blockFour shape)=0 ∧ ∀ x:Plane,H.pair (H.blockFour shape) (H.threeForFour shape x)=0 :=by
  let U:=H.threeForFour shape
  let r:=H.blockFour shape
  have eq (a:Plane) (an:a≠0):H.pair r (U a)=H.form r:=by
    have x:=H.pair_form ev (U a) r
    have qa:H.form (U a)=1:=(H.triple_form triFour1224 tri_inj _ hk hd ev br a).trans
      ((by decide : ∀ a:Plane,a≠0→Chart.anis a=1) a an)
    rw [H.four_pair_small shape hk hd ev br a an,qa] at x
    have q:= (by decide : ∀ a b:F,1=1+a+b→b=a) _ _ x
    exact (dot_comm _ _).trans q
  have e0:=eq (unit 2 0) (by decide)
  have e1:=eq (unit 2 1) (by decide)
  have e2:=eq (unit 2 0+unit 2 1) (by decide)
  change D.quotientPair (H.E.symm r) (H.E.symm (U (unit 2 0+unit 2 1)))=H.form r at e2
  rw [map_add,map_add,map_add] at e2
  change H.pair r (U (unit 2 0))+H.pair r (U (unit 2 1))=H.form r at e2
  rw [e0,e1,CharTwo.add_self_eq_zero] at e2
  refine ⟨e2.symm,fun x=>?_⟩
  by_cases z:x=0
  · rw [z,U.map_zero]; unfold pair; rw [map_zero,map_zero]
  · exact (eq x z).trans e2.symm

structure FourWitt (H:NineChart D m) (shape:H.kind=2) where
  E:PairsSpace≃ₗ[F] Word 6
  form:∀ p w,D.qBase (E (p,w))=Chart.anis p+hyp4 w
  axis:∀ x,E (x,0)=H.E.symm (H.threeForFour shape x)
  atFour:E (0,unit 4 0)=H.E.symm (H.blockFour shape)

private theorem four_hyp (r:Word 4) (rn:r≠0) (rq:hyp4 r=0):
    ∃ E:Word 4≃ₗ[F] Word 4,E (unit 4 0)=r ∧ (∀ x,hyp4 (E x)=hyp4 x) :=by
  have orbit : ∀ g:Word 4,g≠0→hyp4 g=0→∃ z w:Word 4,
      (hyp4 z=1∨z=0) ∧ (hyp4 w=1∨w=0) ∧
      reflectionMap w (reflectionMap z (unit 4 0))=g:=by decide +kernel
  obtain ⟨z,w,hz,hw,e⟩:=orbit r rn rq
  have f (z:Word 4) (h:hyp4 z=1∨z=0) (x:Word 4):hyp4 (reflection z x)=hyp4 x:=by
    rcases h with s|rfl
    · exact reflection_form z s x
    · exact (by decide +kernel : ∀ x:Word 4,hyp4 (reflectionMap 0 x)=hyp4 x) x
  refine ⟨(reflection z).trans (reflection w),e,fun x=>?_⟩
  change hyp4 (reflection w (reflection z x))=hyp4 x
  rw [f w hw,f z hz]

theorem four_witt (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2):
    Nonempty (H.FourWitt shape) :=by
  let U:Plane→ₗ[F] Word 6:=H.E.symm.toLinearMap.comp (H.threeForFour shape)
  let r:=H.E.symm (H.blockFour shape)
  have q (u:Plane):D.qBase (U u)=Chart.anis u:=H.triple_form triFour1224 tri_inj _ hk hd ev br u
  obtain ⟨E,e0,e1,law⟩:=D.anisotropic_split4 hk ev br hr (U (unit 2 0)) (U (unit 2 1))
    ((q _).trans (by decide)) ((q _).trans (by decide))
    ((H.triple_pair triFour1224 tri_inj _ hk hd ev br _ _).trans (by decide))
  have axis (x:Plane):E (x,0)=U x:=by
    have k : ∀ x:Plane,x=0∨x=unit 2 0∨x=unit 2 1∨x=unit 2 0+unit 2 1:=by decide
    rcases k x with rfl|rfl|rfl|rfl
    · change E 0=U 0; rw [map_zero,map_zero]
    · exact e0
    · exact e1
    · change E ((unit 2 0,0)+(unit 2 1,0))=U (unit 2 0+unit 2 1); rw [map_add,map_add,e0,e1]
  let t:=E.symm r
  have ortho (a:Plane):qPair t.1 a=0:=by
    have e:=D.anis_split_pair ev E law t.1 a t.2 0
    change D.quotientPair (E (E.symm r)) (E (a,0))=qPair t.1 a+wPair t.2 0 at e
    rw [E.apply_symm_apply,axis,(by decide : ∀ y:Word 4,wPair y 0=0),add_zero] at e
    exact e.symm.trans ((H.q_four shape hk hd ev br).2 a)
  have tz:t.1=0:=(by decide : ∀ a:Plane,(∀ b:Plane,qPair a b=0)→a=0) _ ortho
  have qr:hyp4 t.2=0:=by
    have e:=law t.1 t.2
    change D.qBase (E (E.symm r))=_ at e
    rw [E.apply_symm_apply,tz,show Chart.anis 0=0 by decide,zero_add] at e
    exact e.symm.trans (H.q_four shape hk hd ev br).1
  have nz:t.2≠0:=by
    intro e
    have k:r=0:=E.symm.map_eq_zero_iff.mp (Prod.ext tz e)
    have j:H.blockFour shape=0:=H.E.symm.map_eq_zero_iff.mp k
    exact (by decide : theFour≠0) (congrArg Subtype.val j)
  obtain ⟨P,p0,pq⟩:=four_hyp t.2 nz qr
  let R:=((LinearEquiv.refl F Plane).prodCongr P).trans E
  refine ⟨⟨R,fun a b=>?_,fun x=>?_,?_⟩⟩
  · change D.qBase (E (a,P b))=_
    rw [law,pq]
  · change E (x,P 0)=_
    rw [map_zero,axis]
    rfl
  · change E (0,P (unit 4 0))=r
    rw [p0,←tz]
    exact E.apply_symm_apply r

end Binary57.NineZero.NineChart
