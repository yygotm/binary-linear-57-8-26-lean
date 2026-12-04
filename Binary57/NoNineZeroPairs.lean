import Binary57.NineZeroPairsInner
import Binary57.NineSingularModelOrbit
import Binary57.NineZeroModelGeometry
import Binary57.NineZeroModel3Checks
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open Binary57.LocalPrices.EvenAux
open NineChart PairsAxes PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

def qPairs (x:Word 6):F:=
  let z:=NineSing28.wittBits x
  Chart.anis z.1.1+Chart.anis z.1.2+Chart.anis z.2

def innerFixed : Finset Space:={((PairsAxes.B,0),PairsAxes.A),((PairsAxes.B,0),PairsAxes.B),((PairsAxes.A,0),PairsAxes.A+PairsAxes.B)}
def pairsFixed (x:Space):Prop:=
  (x.1∈outer∧x.2=0)∨x∈innerFixed
instance (x:Space):Decidable (pairsFixed x):=by unfold pairsFixed; infer_instance

def fixedPairs : Finset (Word 6):=Finset.univ.filter (fun x=>pairsFixed (NineSing28.wittBits x))

theorem model_pairs :
    (∀ x:Word 6,(qPairs x).val=M3.data.quad x) ∧
    (∀ x≠0,M3.data.height x=geometricNine qPairs fixedPairs x):=by decide +kernel

private theorem plane_basis {a b:Plane} (an:a≠0) (bn:b≠0) (ab:a≠b):
    ∃ P:Plane≃ₗ[F] Plane,P PairsAxes.A=a ∧ P PairsAxes.B=b:=by
  let U:=pairSpan a b
  have inj:Function.Injective U:=pairSpan_injective a b an bn ab
  refine ⟨LinearEquiv.ofBijective U ⟨inj,Finite.surjective_of_injective inj⟩,?_,?_⟩
  · change pairSpan a b (unit 2 0)=a
    simp [pairSpan,unit]
  · change pairSpan a b (unit 2 1)=b
    simp [pairSpan,unit]

private theorem plane_anis (P:Plane≃ₗ[F] Plane) (a:Plane):Chart.anis (P a)=Chart.anis a:=by
  have q:∀ a b:Plane,(a=0↔b=0)→Chart.anis a=Chart.anis b:=by decide +kernel
  exact q _ _ P.map_eq_zero_iff

def reorder : Space≃ₗ[F] Plane×Axes :=
  LinearEquiv.prodComm F Axes Plane

theorem no_2223 {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} (H:NineChart D m)
    (large:H.kind=3) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) : False :=by
  obtain ⟨J⟩:=H.pair_witt large hk hd ev br hr
  obtain ⟨E,form,g⟩:=prescribed_axes J.g (J.g_nonsing hk ev hf hi br hr empty)
  obtain ⟨p,w,kind,e0,e1,e2⟩:=J.internal_repeated hk hd ev hi br hr empty E form g
  let u (i:Fin 3):Plane:=(J.pos (right3 (p i))).1
  have un (i:Fin 3):u i≠0:=J.pos_internal ev hr _
  have ui:Function.Injective u:=(J.u_projection_inj ev hr).comp p.injective
  obtain ⟨P,pa,pb⟩:=plane_basis (un 0) (un 1) (fun e=>(by decide : (0:Fin 3)≠1) (ui e))
  have pp:P (PairsAxes.A+PairsAxes.B)=u 2:=by
    rw [map_add,pa,pb]
    exact (by decide +kernel : ∀ a b c:Plane,a≠0→b≠0→c≠0→a≠b→a≠c→b≠c→a+b=c)
      _ _ _ (un 0) (un 1) (un 2) (fun e=>(by decide : (0:Fin 3)≠1) (ui e))
      (fun e=>(by decide : (0:Fin 3)≠2) (ui e)) (fun e=>(by decide : (1:Fin 3)≠2) (ui e))
  have wn:w≠0 ∧ w≠PairsAxes.A:=by rcases kind with rfl|rfl <;> decide
  obtain ⟨R,ra,rb⟩:=plane_basis (by decide : PairsAxes.A≠0) wn.1 (Ne.symm wn.2)
  let T:Axes≃ₗ[F] Axes:=R.prodCongr (LinearEquiv.refl F Plane)
  let pMap:Space≃ₗ[F] PairsSpace:=reorder.trans (P.prodCongr (T.trans E))
  let V:Word 6≃ₗ[F] Word 6:=(NineSing28.wittBits.trans pMap).trans J.E
  have law (x:Word 6):D.qBase (V x)=qPairs x:=by
    let a:=NineSing28.wittBits x
    change D.qBase (J.E (P a.2,E (R a.1.1,a.1.2)))=_
    rw [J.form,form,quad,plane_anis,plane_anis]
    change Chart.anis a.2+(Chart.anis a.1.1+Chart.anis a.1.2)=qPairs x
    change Chart.anis a.2+(Chart.anis a.1.1+Chart.anis a.1.2)=(Chart.anis a.1.1+Chart.anis a.1.2)+Chart.anis a.2
    exact add_comm _ _
  have pOuter (x:Axes):T x∈outer↔x∈outer:=by
    have ne:∀ a:Plane,R a≠0↔a≠0:=fun a=>not_congr R.map_eq_zero_iff
    have same (a:Plane):R a=PairsAxes.A↔a=PairsAxes.A:=by
      constructor
      · intro z; exact R.injective (z.trans ra.symm)
      · intro z; exact (congrArg R z).trans ra
    have c : ∀ a:Plane,(a=PairsAxes.B∨a=PairsAxes.A+PairsAxes.B)↔a≠0∧a≠PairsAxes.A:=by decide
    rw [outer_iff,outer_iff]
    unfold outerCond
    simp only [c]
    change (R x.1≠0 ∧ R x.1≠PairsAxes.A) ∧ x.2≠0 ↔ (x.1≠0 ∧ x.1≠PairsAxes.A) ∧ x.2≠0
    exact and_congr (and_congr (ne x.1) (not_congr (same x.1))) Iff.rfl
  have outerMem (x:Space):
      (∃ i j,pMap x=J.pos (pair2223 i j))↔x.1∈outer ∧ x.2=0:=by
    have o:=J.axes_outer hk ev hi br hr empty E form g
    constructor
    · rintro ⟨i,j,e⟩
      have s:=congrArg Prod.snd e
      change E (T x.1)=(J.pos (pair2223 i j)).2 at s
      have t:T x.1=J.extCoord E i j:=by
        apply E.injective
        exact s.trans (E.apply_symm_apply _).symm
      have z:T x.1∈outer:=by
        rw [←o]
        exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,t.symm⟩
      exact ⟨(pOuter _).mp z,P.map_eq_zero_iff.mp ((congrArg Prod.fst e).trans (J.pos_external ev hr i j))⟩
    · rintro ⟨q,r⟩
      have z: T x.1∈outer:=(pOuter _).mpr q
      rw [←o] at z
      obtain ⟨⟨i,j⟩,_,e⟩:=Finset.mem_image.mp z
      change E.symm (J.pos (pair2223 i j)).2=T x.1 at e
      refine ⟨i,j,Prod.ext ?_ ?_⟩
      · change P x.2=(J.pos (pair2223 i j)).1
        rw [r,map_zero,J.pos_external ev hr]
      · change E (T x.1)=(J.pos (pair2223 i j)).2
        rw [←e,E.apply_symm_apply]
  have f0:pMap ((PairsAxes.B,0),PairsAxes.A)=J.pos (right3 (p 0)):=by
    apply Prod.ext
    · exact pa
    · change E (R PairsAxes.B,0)=(J.pos (right3 (p 0))).2
      rw [rb,←e0]; exact E.apply_symm_apply _
  have f1:pMap ((PairsAxes.B,0),PairsAxes.B)=J.pos (right3 (p 1)):=by
    apply Prod.ext
    · exact pb
    · change E (R PairsAxes.B,0)=(J.pos (right3 (p 1))).2
      rw [rb,←e1]; exact E.apply_symm_apply _
  have f2:pMap ((PairsAxes.A,0),PairsAxes.A+PairsAxes.B)=J.pos (right3 (p 2)):=by
    apply Prod.ext
    · exact pp
    · change E (R PairsAxes.A,0)=(J.pos (right3 (p 2))).2
      rw [ra,show (PairsAxes.A,(0:Plane))=PairsAxes.G from rfl,←e2]; exact E.apply_symm_apply _
  have innerMem (x:Space):(∃ i,pMap x=J.pos (right3 i))↔x∈innerFixed:=by
    constructor
    · rintro ⟨i,e⟩
      obtain ⟨j,rfl⟩:=p.surjective i
      fin_cases j
      · rw [pMap.injective (e.trans f0.symm)]; simp [innerFixed]
      · rw [pMap.injective (e.trans f1.symm)]; simp [innerFixed]
      · rw [pMap.injective (e.trans f2.symm)]; simp [innerFixed]
    · simp only [innerFixed,Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact ⟨p 0,f0⟩
      · exact ⟨p 1,f1⟩
      · exact ⟨p 2,f2⟩
  have marks (x:Word 6):D.planeMarkMass (V x)=if x∈fixedPairs then 1 else 0:=by
    rw [D.mark_mass_indicator hi hr,marked_image H]
    apply if_congr _ rfl rfl
    simp only [Finset.mem_image,Finset.mem_univ,true_and,fixedPairs,Finset.mem_filter]
    have eq (i:Fin 9):H.mark i=V x↔pMap (NineSing28.wittBits x)=J.pos i :=by
      change H.mark i=J.E (pMap (NineSing28.wittBits x))↔_
      constructor
      · intro h
        exact (J.E.symm_apply_apply _).symm.trans ((congrArg J.E.symm h).symm)
      · intro h
        exact (J.E.apply_symm_apply _).symm.trans (congrArg J.E h.symm)
    simp only [eq]
    change (∃ i:Fin 9,pMap (NineSing28.wittBits x)=J.pos i)↔
      ((NineSing28.wittBits x).1∈outer∧(NineSing28.wittBits x).2=0)∨NineSing28.wittBits x∈innerFixed
    rw [←outerMem,←innerMem]
    constructor
    · rintro ⟨i,e⟩
      rcases split_index i with ⟨k,j,rfl⟩|⟨k,rfl⟩
      · exact Or.inl ⟨k,j,e⟩
      · exact Or.inr ⟨k,e⟩
    · rintro (⟨i,j,e⟩|⟨i,e⟩)
      · exact ⟨_,e⟩
      · exact ⟨_,e⟩
  obtain ⟨M,qM⟩:=fit_nine_model M3.data V fixedPairs qPairs law model_pairs.2 marks model_pairs.1 hk ev br hr m
  exact no_fixed_nine_zero M ⟨M3.rows,M3.free,M3.zero,M3.allHits,M3.shape,M3.allPrices⟩ M3.bit0
    (Or.inr M3.count4) qM hk hd ev hf hi br hr empty m top

end Binary57.NineZero
