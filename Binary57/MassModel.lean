import Binary57.JointHalfLoss
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C:BinaryCode 57} {D:Chart C 6 2}

 

structure MassModel (D:Chart C 6 2) (v:Word 6→ℤ) where
  coord : Word 6 ≃ₗ[F] Word 6
  off : ∀ x:Word 6,x≠0→D.layerMass (coord x)=v x

namespace MassModel
variable {v:Word 6→ℤ} (M:MassModel D v)

theorem sum_off (f:Word 6→ℤ) :
    (∑ x∈Finset.univ.erase 0,f (M.coord x))=∑ x∈Finset.univ.erase 0,f x := by
  have a:=Finset.sum_erase_add (s:=Finset.univ) (fun x=>f (M.coord x)) (Finset.mem_univ (0:Word 6))
  rw [map_zero] at a
  have eq : (∑ x:Word 6,f (M.coord x))=∑ x:Word 6,f x := Equiv.sum_comp M.coord.toEquiv f
  rw [eq,←Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ 0)] at a
  exact add_right_cancel a

theorem loss_total (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (ub:delta C≠128) (ξ:Word 2) (ne:ξ≠0) :
    let n : ℤ:=(D.group (dotHom ξ)).card
    16*(∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ)=
      4*(∑ x∈Finset.univ.erase 0,(v x)^2)-64*n+n^2 := by
  dsimp only
  rw [M.sum_off (fun x=>D.loss x ξ)]
  have h:= D.loss_budget hk ev hi ub ξ ne
  have e:(∑ x∈Finset.univ.erase 0,(v x)^2)=∑ x∈Finset.univ.erase 0,(D.layerMass x)^2:=by
    rw [←M.sum_off (fun x=>(D.layerMass x)^2)]
    exact Finset.sum_congr rfl (fun x hx=>congrArg (fun j:ℤ=>j^2) (M.off x (Finset.mem_erase.mp hx).1).symm)
  rw [e]
  exact h

theorem group_energy (hi:Function.Injective (column C)) (ξ:Word 2) :
    (∑ x∈Finset.univ.erase 0,(D.signedGroup (dotHom ξ) (M.coord x))^2)=
      64*((D.group (dotHom ξ)).card:ℤ)-((D.group (dotHom ξ)).card:ℤ)^2 := by
  rw [M.sum_off (fun x=>(D.signedGroup (dotHom ξ) x)^2)]
  exact D.signed_energy hi ξ

theorem parity_degree (ev:∀ x:C,2∣wt x.val) (ξ:Word 2) (ne:ξ≠0) :
    degreeLE 2 (fun x=>((D.halfMass (M.coord x) ξ):F)) := by
  let f : Word 6→F := fun x=>((D.halfMass x ξ):F)
  exact degree_precomp (G:=Word 6) (H:=Word 6) 2 M.coord.toLinearMap.toAddMonoidHom f (D.halfMass_degree ev ξ ne)

theorem parity_origin (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (ξ:Word 2) (ne:ξ≠0) :
    4*D.halfMass (M.coord 0) ξ=((D.group (dotHom ξ)).card:ℤ)+2*D.layerMass 0 := by
  have s:=D.scalar_signal hk ev ub 0 ξ ne
  rw [show D.signedGroup (dotHom ξ) 0=((D.group (dotHom ξ)).card:ℤ) from by simp [signedGroup,sign]] at s
  rw [map_zero]; omega

end MassModel
end Binary57.Chart
