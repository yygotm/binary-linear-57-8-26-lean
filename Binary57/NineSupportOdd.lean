import Binary57.NineSupportGram
import Binary57.PlaneAuxDegree
import Binary57.PlaneNormal
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic
open Binary60.Low (supp mem_supp mulDeg)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
variable {C:BinaryCode 57} (D:Chart C 6 2)

private theorem fixed_odd : (∑ x:Word 6,refSix x*planeModel true x)=1 := by decide +kernel

 
theorem odd_ns_support (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) :
    ((D.goodSupport.filter (fun x=>D.qBase x=1)).card)%2=1 := by
  obtain ⟨j,coord⟩:=D.model_coordinates hk ev hr true br
  let A:PlaneMap D true:=⟨j,coord⟩
  let T:=C.subtype.comp (D.sectionL.comp j.toLinearMap)
  have m (x y:Word 6):dot (T x) (T y)=stdPair 3 0 x y := A.polar ev x y
  have eq (x y:Word 6):dot (T x) (T y)=dot (model 3 0 x) (model 3 0 y):=
    (m x y).trans (model_dot 3 0 x y).symm
  have d3 := (same_polar T (model 3 0) (fun x=>ev (D.sectionL (j x))) (even_model 3 0) eq).1
  have degree : degreeLE 2 (planeModel true) := by
    let g:Word 6→F:=D.qBase
    have h:=degree_precomp (G:=Word 6) (H:=Word 6) 2 j.toLinearMap.toAddMonoidHom g (D.qBase_degree ev)
    have rep:g ∘ j.toLinearMap.toAddMonoidHom=planeModel true :=funext coord
    rwa [rep] at h
  have zero:=degree_sum_zero (mulDeg 3 2 d3 degree) (by decide : 3+2<6)
  change (∑ x:Word 6,(fModel T x-refSix x)*planeModel true x)=0 at zero
  simp only [sub_mul,Finset.sum_sub_distrib,fixed_odd] at zero
  have mass:(∑ x:Word 6,fModel T x*planeModel true x)=1:=sub_eq_zero.mp zero
  have equal : (∑ x:Word 6,heightParity (D.word x 0).val*D.qBase x)=1 := by
    rw [←Equiv.sum_comp j.toEquiv]
    change (∑ x:Word 6,fModel T x*D.qBase (j x))=1
    simp only [coord,mass]
  have row (x:Word 6) : ((if heightParity (D.word x 0).val≠0 ∧ D.qBase x=1 then (1:ℕ) else 0):F)=
      heightParity (D.word x 0).val*D.qBase x :=
    (by decide : ∀ a b:F,((if a≠0 ∧ b=1 then (1:ℕ) else 0):F)=a*b) _ _
  have card : (((D.goodSupport.filter (fun x=>D.qBase x=1)).card:ℕ):F)=1 := by
    simp only [goodSupport,supp,Finset.filter_filter,Finset.card_filter,Nat.cast_sum,apply_ite,Nat.cast_zero,row,equal]
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp card
end Binary57.Chart
