import Binary57.ExceptionNeighbor
namespace Binary57.Marks.ExceptionPlane
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {C : BinaryCode 57} (A:ExceptionPlane C)

def quad (f:A.H→ℤ) (x:A.H) := f x + f (x+A.cH) + f (x+A.eH) + f ((x+A.eH)+A.cH)
def sizes (x:A.H) : ℤ := wt x.val
def rises (x:A.H) : ℤ := height x.val
def bit (x:A.H) : F := halfBit x.val
noncomputable def nsHeight (x:A.H) := N (A.inc x)
def flag (x:A.H) : ℤ := (heightParity x.val).val
def energy (x:A.H) := (A.sizes (x+A.cH)-A.sizes x)^2 +
  (A.sizes (x+A.eH+A.cH)-A.sizes (x+A.eH))^2
def central (x:A.H) := x=0 ∨ x=A.cH ∨ x=A.eH ∨ x=A.dH
instance (x:A.H) : Decidable (A.central x) := by unfold central; infer_instance

theorem c_add_e : A.eH+A.cH=A.dH := by
  apply Subtype.ext; change A.e.val+A.c.val=A.d.val
  rw [←A.sum]; funext i; exact (by decide : ∀ a b:F,a+(a+b)=b) _ _
theorem twice (u:A.H) : u+u=0 := by
  apply Subtype.ext; funext i; exact (by decide : ∀ a:F,a+a=0) _
theorem cancel_word (x y:A.H) (h:x+y=0) : x=y := by
  apply Subtype.ext; funext i; exact (by decide : ∀ a b:F,a+b=0→a=b) _ _ (congrArg (fun t:A.H=>t.val i) h)

theorem quad_sum (f:A.H→ℤ) : ∑ x:A.H,A.quad f x = 4*∑ x:A.H,f x := by
  have shift (t:A.H) : (∑ x:A.H,f (x+t))=∑ x:A.H,f x :=
    Equiv.sum_comp (Equiv.addRight t) f
  simp only [quad,add_assoc,Finset.sum_add_distrib,shift]; ring

theorem size_sum (x:A.H) : A.quad A.sizes x=112 := by
  have pt (i:Fin 57) : (x.val i).val+(x.val i+A.c.val i).val+
      (x.val i+A.e.val i).val+(x.val i+A.e.val i+A.c.val i).val=(if i=A.p then 0 else 2) := by
    by_cases pi:i=A.p
    · subst i; rw [if_pos rfl,(hyper_member.mp x.property).2,A.cp,A.ep]; decide
    · rw [if_neg pi]
      exact (by decide : ∀ a b c:F,¬(b=0 ∧ c=0)→a.val+(a+b).val+(a+c).val+(a+c+b).val=2)
        _ _ _ (fun h=>pi (A.outside_full _ h.1 h.2))
  change ((wt x.val:ℤ)+(wt (x+A.cH).val:ℤ)+(wt (x+A.eH).val:ℤ)+(wt (x+A.eH+A.cH).val:ℤ))=112
  have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>pt i)
  simp only [Finset.sum_add_distrib] at h
  have count:(∑ i:Fin 57,if i=A.p then 0 else 2:ℕ)=112 := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ A.p)]
    rw [Finset.sum_congr rfl (g:=fun _=>2) (fun i hi=>if_neg (Finset.ne_of_mem_erase hi))]
    simp
  rw [count] at h
  have h₁ : wt x.val+wt (x+A.cH).val+wt (x+A.eH).val+wt (x+A.eH+A.cH).val=112 := by
    simpa only [wt,norm_eq_sum,Submodule.coe_add,Pi.add_apply,cH,eH] using h
  exact_mod_cast h₁

theorem complementary (ev:∀ x:C,2∣wt x.val) (x:A.H) : A.bit (x+A.cH) = A.bit x+1 := by
  have e:=halfBit_add (C:=A.H) (fun y=>ev (A.inc y)) x A.cH
  rwa [A.selfRad x,add_zero,show halfBit A.cH.val=1 from A.q_c] at e

theorem quad_rises (ev:∀ x:C,2∣wt x.val) (x:A.H) : A.quad A.rises x=1 := by
  have row (y:A.H) : 4*A.rises y=A.sizes y-28+2*(A.bit y).val := four_height (ev (A.inc y))
  have cp (y:A.H) : (A.bit y).val+(A.bit (y+A.cH)).val=1 := by
    rw [A.complementary ev]; exact (by decide : ∀ z:F,z.val+(z+1).val=1) _
  have h:=A.size_sum x
  unfold quad at h ⊢
  linarith only [row x,row (x+A.cH),row (x+A.eH),row (x+A.eH+A.cH),cp x,cp (x+A.eH),h]

theorem special_weights (x:A.H) (cent:A.central x) :
    (A.sizes x,A.sizes (x+A.cH),A.sizes (x+A.eH),A.sizes (x+A.eH+A.cH))∈
      ([(0,26,44,42),(26,0,42,44),(44,42,0,26),(42,44,26,0)] : List (ℤ×ℤ×ℤ×ℤ)) := by
  have t:A.cH+A.eH=A.dH := (add_comm _ _).trans A.c_add_e
  have u:A.dH+A.cH=A.eH := by rw [←A.c_add_e,add_assoc,A.twice,add_zero]
  have v:A.dH+A.eH=A.cH := by rw [←t,add_assoc,A.twice,add_zero]
  have wc:A.sizes A.cH=26:=by change (wt A.c.val:ℤ)=26; rw [A.cw]; decide
  have we:A.sizes A.eH=44:=by change (wt A.e.val:ℤ)=44; rw [A.ew]; decide
  have wd:A.sizes A.dH=42:=by change (wt A.d.val:ℤ)=42; rw [A.dw]; decide
  rcases cent with h|h|h|h <;> subst x <;> simp [A.twice,A.c_add_e,t,u,v,wc,we,wd,show A.sizes 0=0 by simp [sizes,wt]]

theorem positive_rises (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (x:A.H) (outside:¬A.central x) :
    0≤A.rises x ∧ 0≤A.rises (x+A.cH) ∧ 0≤A.rises (x+A.eH) ∧ 0≤A.rises (x+A.eH+A.cH) := by
  have nz (y:A.H) (ne:y≠0) : 0≤A.rises y := Chart.height_nonneg_word hd ev (A.inc y) (fun h=>ne (Subtype.ext (congrArg (fun z:C=>z.val) h)))
  refine ⟨nz x (fun h=>outside (Or.inl h)),nz _ (fun h=>outside (Or.inr (Or.inl (A.cancel_word _ _ h)))),
    nz _ (fun h=>outside (Or.inr (Or.inr (Or.inl (A.cancel_word _ _ h))))),nz _ ?_⟩
  rw [add_assoc,A.c_add_e]
  exact fun h=>outside (Or.inr (Or.inr (Or.inr (A.cancel_word _ _ h))))
end Binary57.Marks.ExceptionPlane
