import Binary57.NineSupportGram
import Binary57.SevenMaxCheck
import Binary57.PairwiseOneEval
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem goodSupport_zero:(0:Word 6)∈D.goodSupport:=by
  unfold goodSupport
  apply Binary60.Low.mem_supp.mpr
  change heightParity (D.coords (0:Word 6×Word 2)).val≠0
  rw [map_zero]
  norm_num [heightParity,height,halfBit]
  decide

noncomputable def frameSites := D.goodSupport.erase 0

 
theorem frame_eval (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (eight:D.goodSupport.card=8) (e:Fin 7≃D.frameSites) :
    let z:=fun i:Fin 7=>(e i).val
    let T:=D.evalPoints z
    Function.Injective T ∧ T.range=(Binary60.dotLin (fun _=>1 : Word 7)).ker ∧
    (∀ x y:Word 6,dot (T x) (T y)=D.quotientPair x y) := by
  dsimp only
  let z:=fun i:Fin 7=>(e i).val
  let T:=D.evalPoints z
  have move (f:Word 6→F) (fzero:f 0=0):(∑ i:Fin 7,f (z i))=∑ x∈D.goodSupport,f x:=by
    have t:=Equiv.sum_comp e (fun x:D.frameSites=>f x.val)
    change (∑ i:Fin 7,f (z i))=_ at t
    rw [Finset.sum_coe_sort] at t
    have cut:=Finset.sum_erase_add (s:=D.goodSupport) f D.goodSupport_zero
    rw [fzero,add_zero] at cut
    exact t.trans cut
  have polar (x y:Word 6):dot (T x) (T y)=D.quotientPair x y:=by
    change (∑ i:Fin 7,D.quotientPair (z i) x*D.quotientPair (z i) y)=_
    rw [move (fun v=>D.quotientPair v x*D.quotientPair v y) (by simp)]
    exact D.support_gram ev hr x y
  have inject:Function.Injective T:=by
    intro x y eq; apply D.quotientPair_inj hr
    apply LinearMap.ext; intro u
    rw [←polar,←polar,eq]
  have row (x:Word 6):(∑ i:Fin 7,T x i)=0:=by
    change (∑ i:Fin 7,D.quotientPair (z i) x)=0
    rw [move (fun v=>D.quotientPair v x) (by simp),←LinearMap.sum_apply,←map_sum,(D.support_moments ev hr).2.2]
    simp
  refine ⟨inject,?_,polar⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨x,rfl⟩
    change dot (T x) (fun _=>1)=0
    simpa only [dot,mul_one] using row x
  · rw [LinearMap.finrank_range_of_inj inject,Module.finrank_fin_fun]
    have nz:Binary60.dotLin (fun _=>1 : Word 7)≠0:=by
      intro t
      have h:=DFunLike.congr_fun t (Isotropic.unit 7 0)
      exact (by decide : dot (Isotropic.unit 7 0) (fun _=>1)≠0) h
    have t:=Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rw [Module.finrank_fin_fun] at t
    omega

theorem frame_sites_card (eight:D.goodSupport.card=8) : D.frameSites.card=7:=by
  rw [frameSites,Finset.card_erase_of_mem D.goodSupport_zero,eight]

theorem frame_dot (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (eight:D.goodSupport.card=8) (e:Fin 7≃D.frameSites) :
    let z:=fun i:Fin 7=>(e i).val
    let T:=D.evalPoints z
    (∀ i:Fin 7,T (z i)=(fun j=>if j=i then 0 else 1)) ∧
    (∀ x:Word 6,wt (T x)=6→x∈D.frameSites) := by
  dsimp only
  let z:=fun i:Fin 7=>(e i).val
  let T:=D.evalPoints z
  obtain ⟨inj,onto,gram⟩:=D.frame_eval ev hr eight e
  have axis (v:Word 7) (j:Fin 7):dot v (Isotropic.unit 7 j)=v j:=by
    simp [dot,Isotropic.unit,Pi.single_apply,mul_ite]
  have frame (i:Fin 7):T (z i)=fun j=>if j=i then 0 else 1:=by
    funext j
    by_cases h:j=i
    · subst j
      exact (Symplectic.alternating ev (D.word (z i) 0)).trans (by simp)
    · have inR:Isotropic.unit 7 i+Isotropic.unit 7 j∈T.range:=by
        rw [onto]
        exact (by decide : ∀ a b:Fin 7,dot (Isotropic.unit 7 a+Isotropic.unit 7 b) (fun _=>1)=0) i j
      obtain ⟨x,hx⟩:=inR
      have t:=gram (z i) x
      change dot (T (z i)) (T x)=T x i at t
      rw [hx,dot_add_right,axis,axis,
        show T (z i) i=0 from Symplectic.alternating ev (D.word (z i) 0),zero_add] at t
      have u:(Isotropic.unit 7 i+Isotropic.unit 7 j) i=1:=
        (by decide : ∀ a b:Fin 7,a≠b→(Isotropic.unit 7 a+Isotropic.unit 7 b) a=1) i j (Ne.symm h)
      rw [u] at t
      simpa only [h,if_false] using t
  refine ⟨frame,fun x high=>?_⟩
  obtain ⟨i,h⟩:=(by decide +kernel : ∀ a:Word 7,wt a=6→∃ i:Fin 7,a=fun j=>if j=i then 0 else 1) (T x) high
  have eq:x=z i:=inj (h.trans (frame i).symm)
  rw [eq]; exact (e i).property
end Binary57.Chart
