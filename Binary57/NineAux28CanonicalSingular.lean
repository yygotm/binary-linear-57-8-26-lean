import Binary57.NineAux28SingularQuotient
import Binary57.WittQuotientLift
import Binary57.NineAux28Model
namespace Binary57.Chart.NineSing28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic SevenEval WittCoordinates
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def canonicalSites : (Word 2×Word 2)→ₗ[F] Word 5 :=
  ((LinearMap.proj (0:Fin 2)).smulRight (FiveFrame.fat 0)+
    (LinearMap.proj (1:Fin 2)).smulRight (FiveFrame.fat 2)).coprod
  ((LinearMap.proj (0:Fin 2)).smulRight (FiveFrame.edge 0 1)+
    (LinearMap.proj (1:Fin 2)).smulRight (FiveFrame.edge 2 3))

private theorem canonical_sites_inj : Function.Injective canonicalSites := by decide +kernel

private theorem canonical_sites_even : ∀ x,2∣wt (canonicalSites x) := by decide +kernel

noncomputable def canonicalSitesEquiv : (Word 2×Word 2)≃ₗ[F] NineQuotient28.evenFive := by
  let M:=canonicalSites.codRestrict NineQuotient28.evenFive
    (fun x=>(NineQuotient28.mem_evenFive _).mpr (canonical_sites_even x))
  have i:Function.Injective M:=fun x y c=>canonical_sites_inj (congrArg Subtype.val c)
  have d:Module.finrank F M.range=Module.finrank F NineQuotient28.evenFive:=by
    rw [LinearMap.finrank_range_of_inj i,Module.finrank_prod,Module.finrank_fin_fun,NineQuotient28.even_five_dim]
  exact LinearEquiv.ofBijective M ⟨i,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq d)⟩

def markRegion (x:Space):Prop :=
  wt (canonicalSites (x.1.2,x.2))=4 ∧ WittCoordinates.form x=0

instance (x:Space):Decidable (markRegion x) := by unfold markRegion; infer_instance

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 5} (H:NineSing28 D T)

theorem canonical_singular
    (one:((Finset.univ:Finset (Word 2)).filter (fun w=>wt (H.P (0,w)).val=4)).card=1) :
    ∃ E:Space≃ₗ[F] Word 6,(∀ x,D.qBase (E x)=WittCoordinates.form x) ∧
      ∀ x,wt (T.eval (E x))=wt (canonicalSites (x.1.2,x.2)) := by
  obtain ⟨J,e,line⟩:=H.axis_relabel one
  let P:=((canonicalSitesEquiv.trans (NineQuotient28.permEven e)).trans H.P.symm)
  have atP (l w:Word 2):(H.P (P (l,w))).val=FiveFrame.rename e (canonicalSites (l,w)):=by
    change (H.P (H.P.symm (NineQuotient28.permEven e (canonicalSitesEquiv (l,w))))).val=_
    rw [H.P.apply_symm_apply]
    rfl
  have fixed (w:Word 2):(P (0,w)).1=0:=by
    have a:(H.P (P (0,w))).val=(H.P (0,J w)).val:=by
      rw [atP,line]
      congr 1
      exact (by decide +kernel : ∀ w:Word 2,canonicalSites (0,w)=axisForm w) _
    exact congrArg Prod.fst (H.P.injective (Subtype.ext a))
  obtain ⟨E,q,quot⟩:=lift_quotient P fixed
  refine ⟨E.trans H.E,?_,?_⟩
  · rintro ⟨⟨k,l⟩,w⟩
    have qlaw (x:Space):D.qBase (H.E x)=WittCoordinates.form x:=by
      obtain ⟨⟨a,b⟩,c⟩:=x
      exact H.q a b c
    exact (qlaw (E ((k,l),w))).trans (q k l w)
  · rintro ⟨⟨k,l⟩,w⟩
    have site (x:Space):T.eval (H.E x)=(H.P (x.1.2,x.2)).val:=by
      obtain ⟨⟨a,b⟩,c⟩:=x
      exact (H.P_eq a b c).symm
    change wt (T.eval (H.E (E ((k,l),w))))=wt (canonicalSites (l,w))
    rw [site,quot,atP,NineQuotient28.rename_weight]

end Binary57.Chart.NineSing28
