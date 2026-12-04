import Binary57.SmallKernel
namespace Binary57.Chart.Single
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C : BinaryCode 57} {D : Chart C 6 2} (S : Single D)

theorem kernel_sum (f : Word 6 → ℤ) :
    (∑ y:Word 5,f (S.section5 y))=∑ z∈Finset.univ.filter (fun z => D.phase S.p z=0),f z := by
  apply Finset.sum_bij (fun y _ => S.section5 y)
  · intro y _; have m : S.section5 y∈S.section5.range := ⟨y,rfl⟩
    rw [S.onto] at m; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,LinearMap.mem_ker.mp m⟩
  · intro x _ y _ eq; exact S.inj eq
  · intro x hx; have hm := (Finset.mem_filter.mp hx).2
    have mem : x∈(D.phaseLin S.p).ker := hm
    rw [←S.onto] at mem; obtain ⟨y,h⟩ := mem; exact ⟨y,Finset.mem_univ _,h⟩
  · intros; rfl

theorem quadratic_mass (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val) (ell : delta C=112)
    (dim : Module.finrank F (radical C)=2) : mass S.q≤20 := by
  have pm : S.p∈D.group 0 := by rw [S.group_eq]; simp
  have rest := (Finset.mem_filter.mp pm).2
  have sel : Marks.marked C S.p := by
    have sm : S.p∈Marks.selected C := Marks.marked_group D dim ▸ pm; exact (Finset.mem_filter.mp sm).2
  have evalp (z u) : (D.word z u).val S.p=D.phase S.p z := by rw [D.eval,rest]; simp
  have base := D.q_descends hk ev (by omega)
  have g := D.plane_sums (fun x:C => Marks.chi x) (fun z => sign (D.qBase z))
    (fun z u => congrArg sign (base z u))
  rw [show (∑ x:C,Marks.chi x)= -32 by rw [show (∑ x:C,Marks.chi x)=_ from code_sign hk ev,ell]; decide] at g
  have tw := Marks.weighted_column hk ev (by omega) S.p
  rw [if_pos sel,show Marks.gamma C= -32 by rw [Marks.gamma,ell]; decide] at tw
  let cross := fun z => sign (D.phase S.p z)*sign (D.qBase z)
  have mx := D.plane_sums (fun x:C => sign (x.val S.p)*Marks.chi x) cross
    (fun z u => by simp only [Marks.chi,evalp,base,cross])
  rw [mx] at tw
  have bi : Marks.chi (Marks.rep C S.p)≤1 := (by decide : ∀ b:F,sign b≤1) _
  have row (z:Word 6) : 2*(if D.phase S.p z=0 then sign (D.qBase z) else 0)=sign (D.qBase z)+cross z :=
    (by decide : ∀ p q:F,2*(if p=0 then sign q else 0)=sign q+sign p*sign q) _ _
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => row z)
  rw [←Finset.mul_sum,←Finset.sum_filter,←S.kernel_sum,Finset.sum_add_distrib] at h
  change 2*(∑ y,sign (S.q y))=_ at h
  have sw := signed_weight S.q
  change (∑ y,sign (S.q y))=(2:ℤ)^5-2*(mass S.q:ℤ) at sw
  norm_num1 at sw; omega

 

theorem restricted_power (l : Word 2 →+ F) :
    32*((D.group l).card:ℤ)≤∑ y,(D.signedGroup l (S.section5 y))^2 := by
  let phase (i:Fin 57) := (D.phase i).comp S.section5.toAddMonoidHom
  have h (y:Word 5) : D.signedGroup l (S.section5 y)^2=
      ∑ i∈D.group l,∑ j∈D.group l,sign (phase i y)*sign (phase j y) := by
    simp only [signedGroup,pow_two,Finset.sum_mul,Finset.mul_sum,phase,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe]
    exact Finset.sum_comm
  simp_rw [h]; rw [Finset.sum_comm]
  conv_rhs => enter [2,i]; rw [Finset.sum_comm]
  simp_rw [Chart.char_pair]
  have row (i:Fin 57) (hi:i∈D.group l) :
      (32:ℤ)≤∑ j∈D.group l,if phase i=phase j then (Fintype.card (Word 5):ℤ) else 0 := by
    have le := Finset.single_le_sum (f:=fun j => if phase i=phase j then (Fintype.card (Word 5):ℤ) else 0)
      (fun j _ => by split_ifs <;> positivity) hi
    simpa only [ite_true,show Fintype.card (Word 5)=32 by decide,Nat.cast_ofNat] using le
  have e := Finset.sum_le_sum (s:=D.group l) row
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using e

end Binary57.Chart.Single
