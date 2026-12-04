import Binary57.FourQuadricTriples
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators

def triangle {V:Type*} [Add V] [DecidableEq V] (x y:V):Finset V:={x,y,x+y}

theorem triangle_card {V:Type*} [AddCommGroup V] [DecidableEq V] (x y:V)
    (nx:x≠0) (ny:y≠0) (d:x≠y): (triangle x y).card=3 := by
  have a:x≠x+y:=fun eq=>ny (add_left_cancel (eq.symm.trans (add_zero x).symm))
  have b:y≠x+y:=fun eq=>nx (add_right_cancel (eq.symm.trans (zero_add y).symm))
  simp [triangle,a,b,d]

theorem triangle_image {V W:Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [DecidableEq V] [DecidableEq W]
    (e:V→ₗ[F] W) (x y:V):
    (triangle x y).image e=triangle (e x) (e y) := by
  simp [triangle,map_add]

theorem quadric_four_triangles {V:Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (dim:Module.finrank F V=4) (Q:V→F) (q0:Q 0=0) (dq:degreeLE 2 Q)
    (gauss:(∑ x:V,sign (Q x))=4) :
    ∃ a b c d:V,Disjoint (triangle a b) (triangle c d) ∧
      (triangle a b).card=3 ∧ (triangle c d).card=3 ∧
      (Finset.univ.filter (fun x=>Q x=1))=triangle a b∪triangle c d := by
  obtain ⟨E,h⟩:=quadric_four_chart dim Q q0 dq gauss
  let a:Word 4:=![1,0,0,0]
  let b:Word 4:=![0,1,0,0]
  let c:Word 4:=![0,0,1,0]
  let d:Word 4:=![0,0,0,1]
  have image1:(triangle a b).image E=triangle (E a) (E b):=triangle_image E.toLinearMap _ _
  have image2:(triangle c d).image E=triangle (E c) (E d):=triangle_image E.toLinearMap _ _
  have dis:Disjoint (triangle a b) (triangle c d):=by decide
  have size1:(triangle a b).card=3:=by decide
  have size2:(triangle c d).card=3:=by decide
  refine ⟨E a,E b,E c,E d,?_,?_,?_,?_⟩
  · rw [←image1,←image2,Finset.disjoint_image]
    · exact dis
    · exact E.injective
  · rw [←image1,Finset.card_image_of_injective _ E.injective,size1]
  · rw [←image2,Finset.card_image_of_injective _ E.injective,size2]
  · rw [←image1,←image2,←Finset.image_union]
    have check:∀ x:Word 4,twoAnis x=1 ↔ x∈triangle a b∪triangle c d := by decide +kernel
    ext y
    obtain ⟨x,rfl⟩:=E.surjective y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,h,check,Finset.mem_image]
    exact ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨u,hu,e⟩=>(E.injective e) ▸ hu⟩

end Binary57
