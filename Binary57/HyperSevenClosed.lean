import Binary57.HyperIncidenceMean
import Binary57.PlaneImage
import Binary57.SevenTripleLayer
import Binary57.HyperNineClosed
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem vanishing_check {n} (V:Submodule F (Word n)) (small:Module.finrank F V<n) :
    ∃ L:Word n→ₗ[F] F,L≠0 ∧ ∀ x∈V,L x=0 := by
  have h:=Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [Module.finrank_fin_fun] at h
  have ne:V.dualAnnihilator≠⊥:=by intro e; rw [e,finrank_bot] at h; omega
  obtain ⟨L,m,nz⟩:=Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨L,nz,(V.mem_dualAnnihilator L).mp m⟩

theorem hyper_no_seven (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (top:∀ x:C,wt x.val≤44) : D.nConst≠7 := by
  intro m
  have ne:¬(nonsing C).Nonempty:=by intro h; have v:=D.marks_large hk hd ev hf hi (Or.inr branch) hr top h; omega
  have k:(nonsing C).card=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ne)
  let f:=D.siteEval m
  have inj:Function.Injective f:=D.site_injective m (by decide) hk hd ev (by omega)
  have dim:Module.finrank F f.range=6:=(LinearMap.finrank_range_of_inj inj).trans (Module.finrank_fin_fun F)
  obtain ⟨L,nz,zero⟩:=vanishing_check f.range (by omega)
  let S:=D.singularSites.filter (fun y=>D.aConst y=3)
  have lo:=D.frequent_min hk hd ev hf hi branch hr 3 m
  rw [m,k] at lo
  have sub:S.image f⊆SevenLayer.X.filter (fun x=>L x=0):=by
    intro x hx; obtain ⟨y,my,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(D.site_weight m y).trans (Finset.mem_filter.mp my).2⟩,zero _ ⟨y,rfl⟩⟩
  have h:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective S inj] at h
  have cap:=SevenLayer.check_cap L nz
  change _≤(S.card:ℤ) at lo; omega

theorem hyper_only_five (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (top:∀ x:C,wt x.val≤44) : D.nConst=5 :=
  (D.hyper_five_or_seven hk hd ev hf hi branch hr top).resolve_right
    (D.hyper_no_seven hk hd ev hf hi branch hr top)
end Binary57.Chart
