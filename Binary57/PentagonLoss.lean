import Binary57.PentagonTable
import Binary57.LossCutCongruence
namespace Binary57.PentagonModel
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D v)

noncomputable def L (ξ:Word 2) (x:Word 6):ℤ:=if x=0 then 0 else D.loss (M.coord x) ξ
noncomputable def extra (ξ:Word 2) (x:Word 6):ℤ:=if v x=3 ∧ L M ξ x=2 then 1 else 0
noncomputable def fourExtra (ξ:Word 2) (x:Word 6):ℤ:=if v x=4 ∧ L M ξ x=4 then 1 else 0

theorem decomp (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ξ:Word 2) (c:Word 5)
    (h:∀ x,v x=2 ∨ v x=4→(D.halfMass (M.coord x) ξ:F)=scalar c x) (x:Word 6):
    L M ξ x=base c x+2*extra M ξ x+4*fourExtra M ξ x := by
  by_cases z:x=0
  · subst x; simp [L,base,extra,fourExtra,origin]
  have b:=D.half_bounds hd ev (M.coord x) (M.coord.map_ne_zero_iff.mpr z) ξ
  rw [M.off x z] at b
  have q (j:ℤ) (k:F) (m:ℤ) (m0:0≤m) (m4:m≤4) (j0:0≤j) (jm:j≤m)
      (p:m=2 ∨ m=4→(j:F)=k):
      j*(m-j)=(if m=2 ∨ m=4 then (k.val:ℤ)*(m-1) else 0)+
        2*(if m=3 ∧ j*(m-j)=2 then 1 else 0)+4*(if m=4 ∧ j*(m-j)=4 then 1 else 0) := by
    let a:Fin 5:=⟨m.toNat,by omega⟩
    let b:Fin 5:=⟨j.toNat,by omega⟩
    have ta:(a.val:ℤ)=m:=Int.toNat_of_nonneg m0
    have tb:(b.val:ℤ)=j:=Int.toNat_of_nonneg j0
    have t:∀ a b:Fin 5,∀ k:F,(b.val:ℤ)≤a.val→
        (((a.val:ℤ)=2 ∨ (a.val:ℤ)=4)→((b.val:ℤ):F)=k)→
        (b.val:ℤ)*(a.val-b.val)=
        (if (a.val:ℤ)=2 ∨ (a.val:ℤ)=4 then (k.val:ℤ)*(a.val-1) else 0)+
        2*(if (a.val:ℤ)=3 ∧ (b.val:ℤ)*(a.val-b.val)=2 then 1 else 0)+
        4*(if (a.val:ℤ)=4 ∧ (b.val:ℤ)*(a.val-b.val)=4 then 1 else 0) := by decide +kernel
    have hf:((b.val:ℤ)≤a.val):=by rw [ta,tb]; exact jm
    have hp:((a.val:ℤ)=2 ∨ (a.val:ℤ)=4)→((b.val:ℤ):F)=k:=by rw [ta,tb]; exact p
    simpa only [ta,tb] using t a b k hf hp
  have r:=q (D.halfMass (M.coord x) ξ) (scalar c x) (v x) (range x).1 (range x).2 b.1 b.2 (h x)
  unfold base extra fourExtra
  simp only [L,z,if_false,loss,M.off x z]
  exact r

theorem loss_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (ub:delta C≠128)
    (ξ:Word 2) (ne:ξ≠0) :
    ∃ c:Word 5, (∀ x,v x=2 ∨ v x=4→(D.halfMass (M.coord x) ξ:F)=scalar c x) ∧
    (D.halfMass (M.coord 0) ξ:F)=scalar c 0 ∧
    ∀ x,L M ξ x=base c x+2*extra M ξ x+4*fourExtra M ξ x := by
  let f (x:Word 6):F := D.halfMass (M.coord x) ξ
  have deg := M.parity_degree ev ξ ne
  let g:Word 5→F:=f ∘ sectionL
  have degree:degreeLE 2 g:=
    degree_precomp (G:=Word 5) (H:=Word 6) 2 sectionL.toAddMonoidHom f deg
  have nonzero (x:Word 5) (ne:x≠0):sectionL x≠0:=by
    intro z; apply ne; funext i
    have t:=congrFun z i.castSucc
    simpa only [sectionL,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_castSucc,Pi.zero_apply] using t
  obtain ⟨c,h⟩:=reduced_form g degree (fun x nx zv=>by
    have b:=D.half_bounds hd ev (M.coord (sectionL x)) (M.coord.map_ne_zero_iff.mpr (nonzero x nx)) ξ
    rw [M.off _ (nonzero x nx),zv] at b
    have e:D.halfMass (M.coord (sectionL x)) ξ=0:=le_antisymm b.2 b.1
    change (D.halfMass (M.coord (sectionL x)) ξ:F)=0
    rw [e,Int.cast_zero])
  have rep (x:Word 6) (vx:v x=2 ∨ v x=4):(D.halfMass (M.coord x) ξ:F)=scalar c x:=by
    have p:=h (take x)
    change f (sectionL (take x))=scalar c x at p
    rwa [even_section x vx] at p
  refine ⟨c,rep,?_,decomp M hd ev ξ c rep⟩
  have p:=h (0:Word 5)
  change f (sectionL 0)=_ at p
  rw [map_zero] at p
  exact p

theorem total_loss (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (ub:delta C≠128)
    (ξ:Word 2) (ne:ξ≠0) :
    16*(∑ x:Word 6,L M ξ x)=1072-64*((D.group (dotHom ξ)).card:ℤ)+((D.group (dotHom ξ)).card:ℤ)^2 := by
  have t:=M.loss_total hk ev hi ub ξ ne
  dsimp only at t
  have sq:∑ x∈Finset.univ.erase 0,(v x)^2=268:=by
    have u:=Finset.sum_erase_add (s:=Finset.univ) (fun x=>(v x)^2) (Finset.mem_univ 0)
    simpa [origin,square] using u
  rw [sq] at t
  have e:=Finset.sum_erase_add (s:=Finset.univ) (L M ξ) (Finset.mem_univ 0)
  rw [show L M ξ 0=0 by simp [L],add_zero] at e
  have f:(∑ x∈Finset.univ.erase 0,L M ξ x)=∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ:=
    Finset.sum_congr rfl (fun z hz=> if_neg (Finset.mem_erase.mp hz).1)
  rw [←e,f]
  exact t

theorem cut_mod (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (ξ:Word 2) (ne:ξ≠0) (par:2∣(D.group (dotHom ξ)).card) (c:Word 5)
    (decmp:∀ x,L M ξ x=base c x+2*extra M ξ x+4*fourExtra M ξ x) (z:Word 6) :
    (∑ x∈cut z,(v x)^2)/4 % 4=
      ((∑ x∈cut z,base c x)+2*(∑ x∈cut z,extra M ξ x))%4 := by
  have h:=M.loss_cut_congruence hk ev ub ξ ne par (pair z).toAddMonoidHom
  simp only [cut,Finset.sum_filter] 
  change (_/4)%4=( _ + 2*_)%4
  change ((∑ x:Word 6,if p z x=1 then (v x)^2 else 0)/4)%4=
    (∑ x:Word 6,if p z x=1 then D.loss (M.coord x) ξ else 0)%4 at h
  rw [h]
  have eq:(∑ x:Word 6,if p z x=1 then D.loss (M.coord x) ξ else 0)=
      ∑ x:Word 6,if p z x=1 then L M ξ x else 0:=by
    apply Finset.sum_congr rfl; intro x mx; split
    · have nx:x≠0:=by intro e; subst x; simp [p] at *
      rw [L,if_neg nx]
    · rfl
  change (∑ x:Word 6,if p z x=1 then D.loss (M.coord x) ξ else 0)%4=_
  rw [eq]
  simp only [←Finset.sum_filter,decmp,Finset.sum_add_distrib,←Finset.mul_sum]
  omega
end Binary57.PentagonModel
