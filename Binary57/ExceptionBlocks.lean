import Binary57.ExceptionCoset
namespace Binary57.Marks.ExceptionPlane
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {C:BinaryCode 57} (A:ExceptionPlane C)

def block (b:F):Finset (Fin 57) := Finset.univ.filter (fun i=>A.c.val i=1 ∧ A.e.val i=b)
theorem jumps (x:A.H) :
    A.sizes (x+A.cH)-A.sizes x=signed (A.block 0) x.val+signed (A.block 1) x.val ∧
    A.sizes (x+A.eH+A.cH)-A.sizes (x+A.eH)=signed (A.block 0) x.val-signed (A.block 1) x.val := by
  have tab : ∀ a b e:F,
      (((a+b).val:ℤ)-a.val=(if b=1 ∧ e=0 then sign a else 0)+(if b=1 ∧ e=1 then sign a else 0)) ∧
      (((a+e+b).val:ℤ)-(a+e).val=(if b=1 ∧ e=0 then sign a else 0)-(if b=1 ∧ e=1 then sign a else 0)) := by decide
  have t:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>(tab (x.val i) (A.c.val i) (A.e.val i)).1)
  have u:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>(tab (x.val i) (A.c.val i) (A.e.val i)).2)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at t u
  simpa only [sizes,wt,norm_eq_sum,Nat.cast_sum,Submodule.coe_add,Pi.add_apply,cH,eH,signed,block,Finset.sum_filter] using And.intro t u

theorem energy_eq (x:A.H) : A.energy x=2*((signed (A.block 0) x.val)^2+(signed (A.block 1) x.val)^2) := by
  obtain ⟨t,u⟩:=A.jumps x; unfold energy; rw [t,u]; ring

theorem blocks_total : (A.block 0).card+(A.block 1).card=26 := by
  have t:=(A.jumps 0).1
  have w:A.sizes A.cH=26 := by change (wt A.c.val:ℤ)=26; rw [A.cw]; decide
  simp only [zero_add,w,show A.sizes 0=0 by simp [sizes,wt],sub_zero,Submodule.coe_zero,Pi.zero_apply,
    signed,show sign (0:F)=1 by decide,Finset.sum_const, nsmul_eq_mul,mul_one] at t
  exact_mod_cast t.symm

theorem energy_lower (hk:rank C=8) (hf:full C) : 6656≤∑ x:A.H,A.energy x := by
  have rk:=hyper_dim hk hf A.p; change rank A.H=7 at rk
  simp_rw [A.energy_eq]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,signed_second,signed_second,rk]
  have u:=dup_nonneg A.H (A.block 0); have v:=dup_nonneg A.H (A.block 1)
  have c:=A.blocks_total
  norm_num; omega

theorem cardH (hk:rank C=8) (hf:full C) : Fintype.card A.H=128 := by
  have h:=Module.card_eq_pow_finrank (K:=F) (V:=A.H)
  change Fintype.card A.H=Fintype.card F ^ rank A.H at h
  rw [hyper_dim hk hf,show Fintype.card F=2 by decide] at h; exact h

theorem center_cap : (Finset.univ.filter A.central).card≤4 := by
  let S : Finset A.H:={0,A.cH,A.eH,A.dH}
  have sub : Finset.univ.filter A.central⊆S := by intro y my; simpa [S,central] using (Finset.mem_filter.mp my).2
  apply (Finset.card_le_card sub).trans
  dsimp only [S]; exact le_trans (Finset.card_insert_le _ _) (by
    have h:=Finset.card_insert_le A.cH ({A.eH,A.dH}:Finset A.H)
    have g:=Finset.card_insert_le A.eH ({A.dH}:Finset A.H); simp only [Finset.card_singleton] at g; omega)

theorem sum_perp (f:C→ℤ) : (∑ x:A.H,f (A.inc x))=perpMass f A.c := by
  let S := Finset.univ.filter (fun x:C=>dot x.val A.c.val=0)
  let e : A.H ≃ S :=
    {toFun:=fun x=>⟨A.inc x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(A.represents (A.inc x)).trans (hyper_member.mp x.property).2⟩⟩
     invFun:=fun x=>⟨x.val.val,hyper_member.mpr ⟨x.val.property,(A.represents x.val).symm.trans (Finset.mem_filter.mp x.property).2⟩⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  have eq:=Equiv.sum_comp e (fun y:S=>f y.val)
  change (∑ x:A.H,f (A.inc x))=∑ y:S,f y.val at eq
  rw [eq,Finset.sum_coe_sort]; simp only [S,Finset.sum_filter,perpMass]
end Binary57.Marks.ExceptionPlane
