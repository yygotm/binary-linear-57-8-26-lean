import Binary57.SmallSignals
namespace Binary57.Chart.Single
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C : BinaryCode 57} {D : Chart C 6 2} (S : Single D)

private theorem covers_four : ∀ a b u v:Word 2,a≠0 → b≠0 → a≠b → v≠u →
    (u≠0 ∧ u≠perp a ∧ u≠perp b) → v=0 ∨ v=perp a ∨ v=perp b := by
  intro a b u v ha hb ne vu off
  have points (x:Word 2) : x=0 ∨ x=r01 ∨ x=r10 ∨ x=r11 :=
    (by decide : ∀ x:Word 2,x=0 ∨ x=r01 ∨ x=r10 ∨ x=r11) _
  have rest (x:Word 2) (nz:x≠0) := (points x).resolve_left nz
  rcases rest a ha with eq|eq|eq <;> subst a
  all_goals rcases rest b hb with eq|eq|eq <;> subst b
  all_goals rcases rest u off.1 with eq|eq|eq <;> subst u
  all_goals rcases points v with eq|eq|eq|eq <;> subst v
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact (ne rfl).elim | exact (vu rfl).elim | exact (off.2.1 rfl).elim | exact (off.2.2 rfl).elim

theorem sixteen_flat (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ell : delta C=112) (dim : Module.finrank F (radical C)=2)
    (ξ:Word 2) (ne:ξ≠0) (size:(D.group (dotHom ξ)).card=16) : ∀ y,S.b (perp ξ) y=0 := by
  let sig (y:Word 5) := D.signedGroup (dotHom ξ) (S.section5 y)
  let f := S.b (perp ξ)
  have power := S.restricted_power (dotHom ξ)
  rw [size] at power; change 512≤∑ y,(sig y)^2 at power
  have z : sig 0=16 := by simp [sig,Chart.signedGroup,sign,size]
  have f0 := S.origin hk hd ev ell (perp ξ)
  have q0 : S.q 0=0 := by simp [q,qBase,halfBit]
  have row (y:Word 5) : (sig y)^2+16*((f y).val:ℤ)≤
      16*((S.q y).val:ℤ)+(if y=0 then 256 else 0) := by
    by_cases a:y=0
    · subst y; change _+16*((S.b (perp ξ) 0).val:ℤ)≤_; rw [z,f0,q0]; decide
    · rw [if_neg a,add_zero]; exact S.small_signal hk hd ev ell y a ξ ne
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => row y)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  have mq := S.quadratic_mass hk ev ell dim
  have natMass (g:Word 5 → F) : (∑ y:Word 5,((g y).val:ℤ))=(mass g:ℤ) := by unfold mass; rw [Nat.cast_sum]
  have mf := natMass f
  have eq := natMass S.q
  rw [mf,eq] at h
  intro y; by_contra non
  have low := minimum_mass 2 f (S.bdeg ev (perp ξ)) ⟨y,non⟩
  rw [show Fintype.card (Word 5)=32 by decide] at low
  omega

include S in
theorem impossible (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ell : delta C=112) (dim : Module.finrank F (radical C)=2) (top : ∀ x:C,wt x.val≤44) : False := by
  obtain ⟨a,b,an,bn,ab,aw,bw⟩ := S.two_sixteens hk hd ev ell top
  have p := S.sixteen_flat hk hd ev ell dim a an aw
  have q := S.sixteen_flat hk hd ev ell dim b bn bw
  have off (y:Word 5) (ny:y≠0) (u:Word 2) : S.f y u=0 := by
    let T := S.h y
    have even := S.height_sum hk ev ell y
    have bound := (S.q y).val_lt; change (S.q y).val<2 at bound
    have nn (v:Word 2) : 0≤T v := S.nonnegative hd ev ny v
    have rela := sub_eq_zero.mp (p y); have relb := sub_eq_zero.mp (q y)
    change ((T (perp a):ℤ):F)=((T 0:ℤ):F) at rela
    change ((T (perp b):ℤ):F)=((T 0:ℤ):F) at relb
    have unique : perp a≠0 ∧ perp b≠0 ∧ perp a≠perp b :=
      (by decide : ∀ a b:Word 2,a≠0 → b≠0 → a≠b → perp a≠0 ∧ perp b≠0 ∧ perp a≠perp b) _ _ an bn ab
    have cap : (∑ v,T v)≤2 := by change (∑ v,S.h y v)≤_; omega
    have all_even : (∑ v,T v)%2=0 := by change (∑ v,S.h y v)%2=0; omega
    have cast (t:ℤ) : (t:F)=((t%2:ℤ):F) := by
      apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr; omega
    have zero : ((T 0:ℤ):F)=0 := by
      by_contra nz
      have positive (v:Word 2) (h:((T v:ℤ):F)≠0) : 1≤T v := by
        by_contra! lo; have z:T v=0 := by have := nn v; omega
        rw [z,Int.cast_zero] at h; contradiction
      have t0 := positive 0 nz; have ta := positive (perp a) (rela ▸ nz); have tb := positive (perp b) (relb ▸ nz)
      let U : Finset (Word 2) := {0,perp a,perp b}
      have sub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun v _ _ => nn v)
      change (∑ v∈U,T v)≤∑ v,T v at sub
      have az := unique.1; have bz := unique.2.1; have ab' := unique.2.2
      simp [U,Ne.symm az,Ne.symm bz,ab'] at sub; omega
    have ra := rela.trans zero; have rb := relb.trans zero
    have sv := congrArg (fun v:ℤ => (v:F)) even
    change ((∑ v,T v:ℤ):F)=_ at sv
    have rhs : ((2*((S.q y).val:ℤ):ℤ):F)=0 := by rw [Int.cast_mul,show ((2:ℤ):F)=0 by decide,zero_mul]
    rw [rhs,Int.cast_sum] at sv
    let g := fun v:Word 2 => ((T v:ℤ):F)
    have point (v:Word 2) (eq:v≠u) (ne:u≠0 ∧ u≠perp a ∧ u≠perp b) : g v=0 := by
      have covers : v=0 ∨ v=perp a ∨ v=perp b :=
        covers_four _ _ _ _ an bn ab eq ne
      rcases covers with e|e|e <;> subst v; exact zero; exact ra; exact rb
    change g u=0
    by_cases m:u=0 ∨ u=perp a ∨ u=perp b
    · rcases m with e|e|e <;> subst u; exact zero; exact ra; exact rb
    · have ne : u≠0 ∧ u≠perp a ∧ u≠perp b := by tauto
      have red : (∑ v,g v)=g u := Finset.sum_eq_single u (fun v _ h => point v h ne) (by simp)
      exact red.symm.trans sv
  let P : (Word 5×Word 2) →ₗ[F] C := D.coords.toLinearMap.comp (S.section5.prodMap LinearMap.id)
  let F0 := fun x:Word 5×Word 2 => heightParity (P x).val
  have deg : degreeLE 4 F0 := by
    change degreeLE 4 ((fun x:C => heightParity x.val) ∘ P.toAddMonoidHom)
    exact degree_precomp 4 _ _ (height_degree ev)
  have zero : F0 0≠0 := by simp [F0,heightParity,height,halfBit]; decide
  have h := minimum_mass 4 F0 deg ⟨0,zero⟩
  have card : Fintype.card (Word 5×Word 2)=128 := by decide
  have cap (x:Word 5×Word 2) : (F0 x).val≤(if x.1=0 then 1 else 0) := by
    split_ifs with a
    · exact Nat.le_of_lt_succ (F0 x).val_lt
    · change (S.f x.1 x.2).val≤0; rw [off x.1 a x.2]; decide
  have massB := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => cap x)
  change mass F0≤_ at massB
  have count : (∑ x:Word 5×Word 2,if x.1=0 then (1:ℕ) else 0)=4 := by decide +kernel
  rw [count] at massB
  rw [card] at h; omega

end Binary57.Chart.Single
