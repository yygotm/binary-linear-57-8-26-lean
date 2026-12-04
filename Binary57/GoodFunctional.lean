import Binary57.SupportFunctional
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (mulDeg addDeg constDeg card_supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem lin_degree {G:Type*} [AddCommGroup G] [Module F G] (l:G →ₗ[F] F) : degreeLE 1 (fun x => l x) := by
  intro a b x; simp [diff,map_add]

private theorem two_cut_even {C : BinaryCode 57} (e : M ≃ₗ[F] C) (ev : ∀ x:C,2∣wt x.val)
    (p j:Fin 57) : 2∣(∑ x∈Binary58.half C j,if x.val p=0 then ((heightParity x.val).val:ℤ) else 0) := by
  let f (x:C) := heightParity x.val
  let poly (u:M) := heightParity (e u).val*(1+(e u).val p)*(1+(e u).val j)
  have d4 : degreeLE 4 (f ∘ e.toLinearMap.toAddMonoidHom) := degree_precomp 4 _ _ (height_degree ev)
  have lin (i:Fin 57) : degreeLE 1 (fun u:M => (e u).val i) := lin_degree ((lincol C i).comp e.toLinearMap)
  have d : degreeLE 6 poly := mulDeg 5 1 (mulDeg 4 1 d4 (addDeg 1 (constDeg 1 1) (lin p))) (addDeg 1 (constDeg 1 1) (lin j))
  have m := support_even d (by decide)
  rw [card_supp] at m
  obtain ⟨k,hk⟩ := m
  refine ⟨(k:ℤ),?_⟩
  have pt (x:C) : (if x.val j=0 then (if x.val p=0 then ((f x).val:ℤ) else 0) else 0)=
      ((f x*(1+x.val p)*(1+x.val j)).val:ℤ) :=
    (by decide : ∀ a b c:F,(if c=0 then (if b=0 then (a.val:ℤ) else 0) else 0)=((a*(1+b)*(1+c)).val:ℤ)) _ _ _
  rw [Binary58.half,Finset.sum_filter]
  change (∑ x:C,if x.val j=0 then (if x.val p=0 then ((f x).val:ℤ) else 0) else 0)=_
  simp_rw [pt]
  rw [←e.toEquiv.sum_comp (fun x:C => ((f x*(1+x.val p)*(1+x.val j)).val:ℤ))]
  change (∑ u:M,((poly u).val:ℤ))=_
  exact_mod_cast hk

theorem one_on_good {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val)
    (hr : Module.finrank F (radical C)=0) (e : M ≃ₗ[F] C) (p:Fin 57) (c:C)
    (represents : ∀ x:C,dot x.val c.val=x.val p) (good:Good p c) : evalHalf e ev c=1 := by
  have cp : c.val p=0 := (represents c).symm.trans (Symplectic.alternating ev c)
  have nz : c≠0 := by rintro rfl; have h := good.1; simp [wt] at h
  obtain ⟨j,hj⟩ := active_bit nz
  let f (x:C) : ℤ := ((heightParity x.val).val:ℤ)
  let h (x:C) : ℤ := if x.val p=0 then f x else 0
  have sym (x:C) : h (x+c)=h x := by
    dsimp only [h]; change (if x.val p+c.val p=0 then f (x+c) else 0)=_
    rw [cp,add_zero]; by_cases z:x.val p=0
    · simp only [if_pos z,f,good.2 x z]
    · simp only [if_neg z]
  have split := split_sum c j hj h
  simp_rw [sym] at split; rw [Finset.sum_add_distrib] at split
  obtain ⟨v,hv⟩ := two_cut_even e ev p j
  change (∑ x∈Binary58.half C j,h x)=2*v at hv
  let evf (x:C) : ℤ := ((heightParity x.val*dot x.val c.val).val:ℤ)
  have eq (x:C) : f x=h x+evf x := by
    dsimp only [f,h,evf]; rw [represents]
    exact (by decide : ∀ a b:F,(a.val:ℤ)=(if b=0 then (a.val:ℤ) else 0)+((a*b).val:ℤ)) _ _
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eq x)
  rw [Finset.sum_add_distrib,split,hv,←e.toEquiv.sum_comp f,←e.toEquiv.sum_comp evf] at total
  have orig := support_mod_four hk ev hr e
  have ca : (∑ u:M,f (e u))=(mass (fun u => heightParity (e u).val):ℤ) := by unfold f mass; rw [Nat.cast_sum]
  have cb : (∑ u:M,evf (e u))=(mass (supportEval e c):ℤ) := by unfold evf mass supportEval; rw [Nat.cast_sum]
  change (∑ u:M,f (e u))=2*v+2*v+∑ u:M,evf (e u) at total; rw [ca,cb] at total
  change ((mass (supportEval e c)/2:ℕ):F)=1
  rw [show (1:F)=((1:ℕ):F) from rfl,ZMod.natCast_eq_natCast_iff]
  change _%2=1%2; omega

end Binary57.Marks
