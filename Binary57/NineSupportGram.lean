import Binary57.NineSupportStructure
import Binary57.SixSectionGram
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic
open Binary60.Low (supp mem_supp)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem support_moments (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) :
    8≤D.goodSupport.card ∧ 2∣D.goodSupport.card ∧ (∑ y∈D.goodSupport,y)=0 := by
  let L:=D.sectionL.toAddMonoidHom
  have deg:degreeLE 4 ((fun x:C=>heightParity x.val) ∘ L):=degree_precomp 4 L _ (height_degree ev)
  exact ⟨height_on_six D ev hr,support_even deg (by decide),support_sum deg (by decide)⟩

theorem support_gram (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) (u v:Word 6) :
    (∑ y∈D.goodSupport,D.quotientPair y u*D.quotientPair y v)=D.quotientPair u v := by
  let V:=Word 6
  obtain ⟨e,coord⟩:=standard_exists 3 V D.quotientPair
    (fun x=>alternating ev (D.word x 0)) (fun x y=>dot_comm _ _) (D.quotientPair_inj hr)
    (by rw [Module.finrank_fin_fun])
  let T:=C.subtype.comp (D.sectionL.comp e.toLinearMap)
  let B:DualPair V:=e.toLinearMap.dualMap.comp (D.quotientPair.comp e.toLinearMap)
  have b (x y:V) : B x y=D.quotientPair (e x) (e y):=rfl
  have std (x y:V):B x y=stdPair 3 0 x y:=coord x y
  have mat (x y:V):dot (T x) (T y)=B x y:=dot_comm _ _
  have gram:=six_gram_isometry T (fun x=>ev (D.sectionL (e x))) B std mat
  obtain ⟨a,rfl⟩:=e.surjective u
  obtain ⟨c,rfl⟩:=e.surjective v
  have g:=DFunLike.congr_fun (DFunLike.congr_fun gram a) c
  rw [weighted_apply] at g
  unfold goodSupport supp
  rw [Finset.sum_filter]
  let r (y:V):F:=heightParity (D.word y 0).val*D.quotientPair y (e a)*D.quotientPair y (e c)
  have eq (y:V) : (if heightParity (D.word y 0).val≠0 then D.quotientPair y (e a)*D.quotientPair y (e c) else 0)=r y := by
    rcases Binary60.Low.bitCases (heightParity (D.word y 0).val) with h|h
    · simp [r,h]
    · simp [r,h]
  simp only [eq]
  rw [←e.toEquiv.sum_comp r]
  exact g
end Binary57.Chart
