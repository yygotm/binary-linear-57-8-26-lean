import Binary57.RestrictedScalarWalsh
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

private theorem half_values (ξ:Word 2) (ne:ξ≠0) :
    ∃ a b:Word 2,∀ g:Word 2→F,(∑ u:Word 2,if dot ξ u=1 then g u else 0)=g (a+b)-g a := by
  rcases (show ξ=r01 ∨ ξ=r10 ∨ ξ=r11 by
      exact (by decide : ∀ t:Word 2,t≠0→t=r01 ∨ t=r10 ∨ t=r11) ξ ne) with h|h|h
  · rw [h]; refine ⟨r01,r10,?_⟩
    intro g; rw [sum_four]
    simp only [show dot r01 0 = 0 by decide, show dot r01 r01 = 1 by decide, show dot r01 r10 = 0 by decide, show dot r01 r11 = 1 by decide,show r01+r10=r11 by decide,zero_ne_one,ite_false,ite_true]
    exact (by decide : ∀ a b:F,0+a+0+b=b-a) _ _
  · rw [h]; refine ⟨r10,r01,?_⟩
    intro g; rw [sum_four]
    simp only [show dot r10 0 = 0 by decide, show dot r10 r01 = 0 by decide, show dot r10 r10 = 1 by decide, show dot r10 r11 = 1 by decide,show r10+r01=r11 by decide,zero_ne_one,ite_false,ite_true]
    exact (by decide : ∀ a b:F,0+0+a+b=b-a) _ _
  · rw [h]; refine ⟨r01,r11,?_⟩
    intro g; rw [sum_four]
    simp only [show dot r11 0 = 0 by decide, show dot r11 r01 = 1 by decide, show dot r11 r10 = 1 by decide, show dot r11 r11 = 0 by decide,show r01+r11=r10 by decide,zero_ne_one,ite_false,ite_true]
    exact (by decide : ∀ a b:F,0+a+b+0=b-a) _ _

private theorem halfRealize (ξ:Word 2) (ne:ξ≠0) :
    ∃ a t:Word 2,∀ z:Word 6,((D.halfMass z ξ):F)=
      diff (D.rootL t) (fun x:C=>heightParity x.val) (D.sectionL z+D.rootL a) := by
  obtain ⟨a,t,h⟩:=half_values ξ ne
  let L:=D.sectionL
  let f:=fun x:C=>heightParity x.val
  refine ⟨a,t,?_⟩
  intro z
  have row :((D.halfMass z ξ):F)=diff (D.rootL t) f (L z+D.rootL a) := by
    unfold halfMass
    simp only [Int.cast_sum,apply_ite,Int.cast_zero]
    change (∑ u:Word 2,if dot ξ u=1 then heightParity (D.word z u).val else 0)=_
    rw [h (fun u=>heightParity (D.word z u).val)]
    have val (u:Word 2):L z+D.rootL u=D.word z u := by
      change D.coords (z,0)+D.coords (0,u)=D.coords (z,u)
      rw [←map_add]; simp
    have sh:L z+D.rootL a+D.rootL t=D.word z (a+t) := by rw [add_assoc,←map_add,val]
    rw [diff,sh,val]
  exact row

 
theorem halfMass_degree (ev:∀ x:C,2∣wt x.val) (ξ:Word 2) (ne:ξ≠0) :
    degreeLE 2 (fun z=>((D.halfMass z ξ):F)) := by
  obtain ⟨a,t,h⟩:=D.halfRealize ξ ne
  let f := fun x:C=>heightParity x.val
  have rt:D.rootL t∈radical C := D.root t
  have dg := FiveFrame.radical_difference_deg ev rt
  have r := Binary60.Low.translateDeg 2 (D.rootL a) dg
  let J := D.sectionL.toAddMonoidHom
  let g := fun x:C=>diff (D.rootL t) f (x+D.rootL a)
  have d := degree_precomp (G:=Word 6) (H:=C) 2 J g r
  let target : Word 6→F := fun z=>((D.halfMass z ξ):F)
  have eq : target=g ∘ J := funext h
  exact (congrArg (fun i:Word 6→F=>degreeLE 2 i) eq).mpr d

end Binary57.Chart
