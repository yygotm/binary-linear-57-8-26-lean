import Binary57.SixOddFrameCount
import Binary57.AxesFrameFour
import Binary57.NineAux28SingularModels
namespace Binary57.Chart.OddSixCoordinates
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation WittCoordinates NineQuotient28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def asTwo : Word 4≃ₗ[F] (Plane×Plane) where
  toFun w:=(![w 0,w 1],![w 2,w 3])
  invFun p:=![p.1 0,p.1 1,p.2 0,p.2 1]
  left_inv w:=by funext i; fin_cases i <;> rfl
  right_inv p:=by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
  map_add' x y:=by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
  map_smul' c x:=by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

def padTwo : Word 4→ₗ[F] Word 6:=block33.comp asTwo.toLinearMap

def inverseTwo (x:Word 6):Word 4:=![x 0,x 1,x 3,x 4]
private theorem blockInj : Function.Injective block33:=by
  intro a b h
  apply asTwo.symm.injective
  exact (by decide +kernel : ∀ a b:Plane×Plane,block33 a=block33 b→asTwo.symm a=asTwo.symm b) a b h

theorem blocks_equiv : ∃ P:(Plane×Plane)≃ₗ[F] oddCuts true,∀ a,(P a).val=block33 a:=by
  let L:=block33.codRestrict (oddCuts true) (by decide +kernel : ∀ a:Plane×Plane,block33 a∈oddCuts true)
  have li:Function.Injective L:=fun a b e=>blockInj (congrArg Subtype.val e)
  have dim:Module.finrank F L.range=Module.finrank F (oddCuts true):=by
    rw [LinearMap.finrank_range_of_inj li,Module.finrank_prod,Module.finrank_fin_fun,odd_cuts_dim]
  exact ⟨LinearEquiv.ofBijective L ⟨li,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq dim)⟩,fun _=>rfl⟩

private theorem complementWeight : ∀ a:Plane×Plane,∀ j:F,
    wt (block33 a+j • (1:Word 6))=
    if j=0 then (if a.1=0 then 0 else 2)+(if a.2=0 then 0 else 2) else
    6-((if a.1=0 then 0 else 2)+(if a.2=0 then 0 else 2)):=by decide +kernel

def frameTwo (four:Bool):Finset (Plane×Plane):=
  if four then AxesFrame.normalFour else AxesFrame.normalFrame

def qTwo (four:Bool) (w:Word 4):F:=if w=0∨asTwo w∈frameTwo four then 0 else 1

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} {b:Bool}
  (H:OddSixCoordinates D T b)

theorem canon_two (three:H.three=true) (four:Bool)
    (fours:(ellipticFrame.filter (fun w=>isHigh (H.J w).val)).card=if four then 4 else 2):
    ∃ B:Word 4≃ₗ[F] Word 4,
      (∀ w,ell4 (B w)=qTwo four w) ∧
      (∀ p w,wt (T.eval (H.E (p,B w)))=wt (padTwo w+p 1 • (1:Word 6))) :=by
  obtain ⟨P,pad⟩:=blocks_equiv
  let J:Word 4≃ₗ[F] (Plane×Plane):=
    H.J.trans ((LinearEquiv.ofEq (oddCuts H.three) (oddCuts true) (by rw [three])).trans P.symm)
  have eq (w:Word 4):block33 (J w)=(H.J w).val:=by
    rw [←pad]
    change (P (P.symm ((LinearEquiv.ofEq _ _ (congrArg oddCuts three)) (H.J w)))).val=_
    rw [P.apply_symm_apply]
    rfl
  let S:=ellipticFrame.map J.toEquiv.toEmbedding
  have fr:AxesFrame.Frame S:=by
    refine ⟨by rw [Finset.card_map,elliptic_frame_card],fun m0=>?_,?_,?_⟩
    · obtain ⟨p,hp,z⟩:=Finset.mem_map.mp m0
      exact (Finset.mem_filter.mp hp).2.1 (J.map_eq_zero_iff.mp z)
    · rw [Finset.sum_map]
      change (∑ w∈ellipticFrame,J w)=0
      rw [←map_sum,elliptic_frame_sum,map_zero]
    · intro a ha b hb ne ba
      obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp ha
      obtain ⟨w,hw,rfl⟩:=Finset.mem_map.mp hb
      change J v+J w∈S at ba
      rw [←map_add] at ba
      obtain ⟨p,hp,e⟩:=Finset.mem_map.mp ba
      have q:p=v+w:=J.injective e
      have bad : ∀ v w:Word 4,v≠0→ell4 v=0→w≠0→ell4 w=0→v≠w→
          ¬(v+w≠0 ∧ ell4 (v+w)=0):=by decide +kernel
      have z:v+w∈ellipticFrame:=q ▸ hp
      exact bad v w (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2
        (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2
        (fun t=>ne (congrArg J t)) (Finset.mem_filter.mp z).2
  have grid (w:Word 4):isHigh (H.J w).val↔Chart.grid (J w):=by
    rw [←eq]
    exact high_grid _
  have gc:(S.filter Chart.grid).card=if four then 4 else 2:=by
    have f:S.filter Chart.grid=(ellipticFrame.filter (fun w=>isHigh (H.J w).val)).map J.toEquiv.toEmbedding:=by
      ext p
      simp only [S,Finset.mem_filter,Finset.mem_map]
      change ((∃ y∈ellipticFrame,J y=p) ∧ Chart.grid p)↔
        ∃ y,(y∈ellipticFrame ∧ isHigh (H.J y).val) ∧ J y=p
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,h⟩; exact ⟨y,⟨hy,(grid y).mpr h⟩,rfl⟩
      · rintro ⟨y,⟨hy,h⟩,rfl⟩; exact ⟨⟨y,hy,rfl⟩,(grid y).mp h⟩
    rw [f,Finset.card_map,fours]
  obtain ⟨A,law,normal⟩:∃ A:(Plane×Plane)≃ₗ[F] (Plane×Plane),AxesFrame.PreservesBlocks A ∧
      (frameTwo four).map A.toEquiv.toEmbedding=S:=by
    cases four
    · exact AxesFrame.normal_form fr gc
    · exact AxesFrame.normal_form_four fr gc
  let B:=asTwo.trans (A.trans J.symm)
  have JB (w:Word 4):J (B w)=A (asTwo w):=J.apply_symm_apply _
  refine ⟨B,fun w=>?_,fun p w=>?_⟩
  · have m:B w∈ellipticFrame↔asTwo w∈frameTwo four:=by
      have eq:J (B w)∈S↔B w∈ellipticFrame:=by simp [S]
      rw [JB,←normal] at eq
      have h:A (asTwo w) ∈ (frameTwo four).map A.toEquiv.toEmbedding ↔ asTwo w∈frameTwo four:=by simp
      exact eq.symm.trans h
    have bits : ∀ w:Word 4,ell4 w=if w=0∨w∈ellipticFrame then 0 else 1:=by decide
    rw [bits,qTwo]
    exact if_congr (or_congr B.map_eq_zero_iff m) rfl rfl
  · rw [←coordinate_permute_wt H.perm,H.valLaw,←eq,JB]
    have levels (x:Plane×Plane):
        ((if (A x).1=0 then 0 else 2)+(if (A x).2=0 then 0 else 2):ℕ)=
        (if x.1=0 then 0 else 2)+(if x.2=0 then 0 else 2):=by
      have z:A x=0↔x=0:=A.map_eq_zero_iff
      have g:=law x
      exact (by decide +kernel : ∀ a b:Plane×Plane,(a=0↔b=0)→(Chart.grid a↔Chart.grid b)→
        ((if a.1=0 then 0 else 2)+(if a.2=0 then 0 else 2):ℕ)=
        (if b.1=0 then 0 else 2)+(if b.2=0 then 0 else 2)) _ _ z g
    change wt (block33 (A (asTwo w))+p 1 • (1:Word 6))=wt (block33 (asTwo w)+p 1 • (1:Word 6))
    rw [complementWeight,complementWeight,levels]

end Binary57.Chart.OddSixCoordinates
