import Binary57.EllipticAuxWeight
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57}
 
def obs (x v:C) : ℤ:=(dot x.val v.val).val
theorem obs_weight (v:C) : (∑ x:C,N x*obs x v)=auxWeight v := by
  apply Finset.sum_congr rfl; intro x _
  rcases Binary60.Low.bitCases (dot x.val v.val) with q|q <;> simp only [obs,q,ZMod.val_one,ZMod.val_zero,
    Nat.cast_zero,Nat.cast_one,mul_one,mul_zero,ite_true,zero_ne_one,ite_false]

theorem aux_mod_four (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) (u:C) :
    (auxWeight u-(wt u.val:ℤ))%4=0 := by
  by_cases z:u=0
  · subst u; simp [auxWeight,dot,wt]
  have w:=aux_weight_formula hk ev hf hi ell hr empty u z
  have e:=ev u; split_ifs at w <;> omega

theorem aux_gram (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) (c v:C) :
    ((∑ x:C,N x*obs x c*obs x v : ℤ):F)=dot c.val v.val := by
  have bit (a b:F) : ((a+b).val:ℤ)+2*(a.val:ℤ)*b.val=a.val+b.val:=by revert a b; decide
  have row (x:C) : N x*obs x (c+v)+2*(N x*obs x c*obs x v)=N x*obs x c+N x*obs x v:=by
    unfold obs; rw [Submodule.coe_add,dot_add_right]
    linear_combination N x*bit (dot x.val c.val) (dot x.val v.val)
  have s:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>row x)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,obs_weight] at s
  have w:=weight_add c.val v.val
  change wt (c+v).val+2*overlap c.val v.val=wt c.val+wt v.val at w
  have mod4:=aux_mod_four hk ev hf hi ell hr empty
  have a:=mod4 c; have b:=mod4 v; have t:=mod4 (c+v)
  change _ = ∑ i,c.val i*v.val i
  rw [←overlap_mod]; change _=((overlap c.val v.val:ℤ):F)
  apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr; omega

theorem slice_vector (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) (c v:C) :
    ((∑ x:C,(if dot x.val c.val=0 then N x else 0)*obs x v : ℤ):F)=dot c.val v.val := by
  have row (x:C) : (if dot x.val c.val=0 then N x else 0)*obs x v=N x*obs x v-N x*obs x c*obs x v:=by
    rcases Binary60.Low.bitCases (dot x.val c.val) with q|q <;> simp only [obs,q,ZMod.val_one,ZMod.val_zero,Nat.cast_zero,Nat.cast_one,
      ite_true,ite_false,one_ne_zero,mul_zero,zero_mul,sub_zero,mul_one,sub_self]
  simp only [row,Finset.sum_sub_distrib,obs_weight,Int.cast_sub,aux_gram hk ev hf hi ell hr empty]
  have a:=aux_mod_four hk ev hf hi ell hr empty v; have e:=ev v
  have zero:(auxWeight v:F)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega)
  rw [zero]; exact (by decide : ∀ q:F,0-q=q) _
end Binary57.Marks
