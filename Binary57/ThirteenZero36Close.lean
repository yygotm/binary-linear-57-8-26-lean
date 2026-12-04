import Binary57.ThirteenZeroCoordinates
import Binary57.ThirteenTranslatedMeaning
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open TenComplement TenComplement.Split
open LocalPrices.ThirteenTranslated
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem no_thirteen_zero_36 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (m:D.nConst=13) (zero:D.markSum=0)
    (w:mass (D.auxG 6)=36) : False := by
  let g:=D.auxG 6
  obtain ⟨T,_,Q,_,_,fwd,inj,even,cap,_,half⟩:=D.thirteen_36_embeds_fourier hk hd ev hf hi br hr empty m zero w
  obtain ⟨S,center,model,support⟩:=normalized_eval D hk ev br hr T inj cap even
    (D.thirteen_exception_singular hk ev hf hi br hr empty m zero w T) Q half
  let L:=transport D hr S
  let o:=L (T.point center)
  have formG (y:Word 6):g y=if L y+o∈pointsA then 1 else 0:=by
    have inverse:=recover_dual D hr g Q fwd y
    have form:(D.FT (fun x=>sign (Q x)) y)=
        ∑ x:Word 6,sign (split J J K (read x)+(countBlocks (read x):F))*sign (dot (L y+o) x) := by
      change (∑ x:Word 6,sign (Q x)*D.pk y x)=_
      symm
      apply Fintype.sum_equiv S.toEquiv
      intro x
      change _=sign (Q (S x))*D.pk y (S x)
      rw [model,pk,←transport_apply D hr S y,←transport_apply D hr S (T.point center),
        dot_add_left]
      simp only [sign_add]
      ring
    rw [form,walsh_model] at inverse
    by_cases a:L y+o∈pointsA
    · rw [if_pos a] at inverse ⊢
      exact (Binary60.Low.bitCases _).resolve_left (fun z=>by
        rw [z,show sign (0:F)=1 by decide] at inverse; omega)
    · rw [if_neg a] at inverse ⊢
      exact (Binary60.Low.bitCases _).resolve_right (fun z=>by
        rw [z,show sign (1:F)= -1 by decide] at inverse; omega)
  have fo:o∈pointsA:=by
    have x:=formG 0
    rw [map_zero,zero_add] at x
    by_contra n
    rw [if_neg n] at x
    have g0:g 0=1:=by simp [g,auxG,aConst,qBase,halfBit,rho]; decide
    rw [g0] at x
    exact one_ne_zero x
  have excess (y:Word 6) : D.excess y=if L y+o∈pointsE then 1 else 0 := by
    rw [T.complete]
    have E:y∈Finset.univ.image T.point ↔
        L y+o∈Finset.univ.image (fun j:Fin 10=>L (T.point j+T.point center)) := by
      constructor
      · rintro ha
        obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp ha
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,map_add _ _ _⟩
      · intro ha
        obtain ⟨j,_,hj⟩:=Finset.mem_image.mp ha
        rw [map_add] at hj
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,L.injective (add_right_cancel hj)⟩
    have equiv' := E.trans ((support (L y+o)).symm)
    by_cases h:y∈Finset.univ.image T.point
    · rw [if_pos h,if_pos (equiv'.mp h)]
    · rw [if_neg h,if_neg (fun q=>h (equiv'.mpr q))]
  have each (y:Word 6) (ny:y≠0):D.layerMass y=2*((g y).val:ℤ)+4*D.excess y := by
    have z:=D.heights_plane hk ev (by omega) y
    change 2*D.layerMass y=_ at z
    rw [m] at z
    have a:=D.eval_parity hr y
    rw [zero,map_zero,LinearMap.zero_apply] at a
    have par:2∣D.aConst y:=(ZMod.natCast_eq_zero_iff _ 2).mp a
    have twice:2∣D.layerMass y:=by omega
    have div := D.aux_parity hk ev br hr 6 m y ny
    have mod2:=congrArg (fun b:F=>(b.val:ℤ)) div
    rw [ZMod.val_intCast] at mod2
    change D.auxD y%2=↑(ZMod.val (g y)) at mod2
    have e:D.auxD y=D.layerMass y/2:=by simp only [auxD,if_neg ny,layerMass]
    change D.layerMass y=2*((g y).val:ℤ)+4*(D.auxD y/2)
    rw [e] at mod2 ⊢
    omega
  apply no_translated_model L.symm o fo _ hk hd ev hf hi br hr empty m
  intro x nx
  let y:=L.symm (x+o)
  have dy:y≠0:=L.symm.map_ne_zero_iff.mpr (fun h=>nx ((add_eq_zero_iff_eq _ _).mp h))
  have lx:L y+o=x:=by
    have oo:o+o=0:=by funext i; exact CharTwo.add_self_eq_zero _
    simp only [y,LinearEquiv.apply_symm_apply,add_assoc,oo,add_zero]
  change D.layerMass y=v x
  rw [each y dy,formG,excess,lx]
  by_cases a:x∈pointsA
  · have e:x∉pointsE:=fun e=>Finset.disjoint_left.mp points.2.2 a e
    rw [if_pos a,if_neg e,v,if_pos a]
    decide
  · rw [if_neg a,v,if_neg a]
    split <;> decide

end Binary57.Chart
