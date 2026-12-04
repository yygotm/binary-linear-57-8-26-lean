import Binary57.EllipticAuxWeight
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {X:Type*} [Fintype X] [DecidableEq X]
def atom (a x:X) : ℤ:=if x=a then 1 else 0
theorem atom_sum (a:X) : ∑ x:X,atom a x=1:=by simp [atom]
theorem atom_obs (a:X) (g:X→ℤ) : ∑ x:X,atom a x*g x=g a:=by simp [atom,ite_mul]
theorem extract_one (f:X→ℤ) (non:∀ x,0≤f x) (mass:0<∑ x,f x) :
    ∃ a,∀ x,atom a x≤f x := by
  have pos:∃ a,0<f a:=by
    by_contra! no; have b:=Finset.sum_nonpos (s:=Finset.univ) (fun x _=>no x); omega
  obtain ⟨a,p⟩:=pos; refine ⟨a,fun x=>?_⟩; by_cases z:x=a
  · subst x; simp [atom]; omega
  · simpa [atom,z] using non x

theorem mass_two (f:X→ℤ) (non:∀ x,0≤f x) (mass:(∑ x,f x)=2) :
    ∃ a b,∀ x,f x=atom a x+atom b x := by
  obtain ⟨a,ha⟩:=extract_one f non (by omega)
  let g:=fun x=>f x-atom a x
  have gn (x):0≤g x:=sub_nonneg.mpr (ha x)
  have gs:(∑ x,g x)=1:=by simp [g,Finset.sum_sub_distrib,mass,atom_sum]
  obtain ⟨b,hb⟩:=extract_one g gn (by omega)
  have tot:(∑ x,(g x-atom b x))=0:=by rw [Finset.sum_sub_distrib,gs,atom_sum]; decide
  have eq:∀ x,g x-atom b x=0:=fun x=>(Finset.sum_eq_zero_iff_of_nonneg (fun y _=>sub_nonneg.mpr (hb y))).mp tot x (Finset.mem_univ _)
  refine ⟨a,b,fun x=>?_⟩; have h:=eq x; dsimp [g] at h; omega
end Binary57.Marks
