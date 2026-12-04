import Binary57.PlaneCost20
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem plane_twice (hr:Module.finrank F (radical C)=2) (f:Word 6→ℤ) (y:Word 6):
    D.FT (D.FT f) y=64*f y := by
  unfold FT; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  calc
    _=∑ x,f x*∑ a:Word 6,D.pk (x+y) a:=by
      apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [D.pk_add,D.pk_symm a x]; ring
    _=_:=by
      have eq (x:Word 6):x+y=0 ↔ x=y:=add_eq_zero_iff_eq _ _
      simp [D.plane_orthogonal hr,eq,mul_ite,mul_comm]

theorem plane_pair (f g:Word 6→ℤ):
    (∑ x,D.FT f x*g x)=∑ x,f x*D.FT g x:=by
  unfold FT; simp_rw [Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  rw [D.pk_symm y x]; ring

theorem plane_norm (hr:Module.finrank F (radical C)=2) (f:Word 6→ℤ) :
    (∑ x,(D.FT f x)^2)=64*∑ x,(f x)^2:=by
  have e:=D.plane_pair f (D.FT f); simp_rw [D.plane_twice hr] at e
  simp only [pow_two]; rw [e,Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem mult_eval_bits (f:Word 6→ℤ) (t:Word 6):
    2*D.multEval f t=(∑ x,f x)-D.FT f t:=by
  have row (x:Word 6):2*(f x*((D.quotientPair x t).val:ℤ))=f x-f x*D.pk t x:=by
    rw [D.pk_symm t x]; have a:2*((D.quotientPair x t).val:ℤ)=1-D.pk x t:=(by decide : ∀ b:F,2*(b.val:ℤ)=1-sign b) _
    linear_combination f x*a
  unfold multEval FT; rw [Finset.mul_sum]; simp_rw [row]; rw [Finset.sum_sub_distrib]

theorem eval_moments (hr:Module.finrank F (radical C)=2) (f:Word 6→ℤ) (z:f 0=0) :
    (∑ p,D.multEval f p)=32*∑ x,f x ∧
    (∑ p,(D.multEval f p)^2)=16*((∑ x,f x)^2+∑ x,(f x)^2) := by
  have s:=D.plane_twice hr f 0
  change (∑ x,D.FT f x*D.pk 0 x)=64*f 0 at s
  simp only [pk,map_zero,LinearMap.zero_apply,show sign 0=1 by decide,mul_one,z,mul_zero] at s
  have row:=D.mult_eval_bits f
  have a:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>row x)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul,s] at a
  have pt (x:Word 6):4*(D.multEval f x)^2=(∑ y,f y)^2-2*(∑ y,f y)*D.FT f x+(D.FT f x)^2:=by
    nlinarith [congrArg (·^2) (row x)]
  have b:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>pt x)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul,s,mul_zero,sub_zero,D.plane_norm hr] at b
  constructor <;> omega

theorem mark_mass_indicator (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2) (p:Word 6):
    D.planeMarkMass p=if p∈(D.group 0).image D.frequency then 1 else 0:=by
  have m {i:Fin 57} (z:i∈D.group 0):marked C i:=(Finset.mem_filter.mp (show i∈selected C from marked_group D hr ▸ z)).2
  have inj:Set.InjOn D.frequency (D.group 0:Finset _):=fun x a y b e=>D.frequency_inj hi x y (m a) (m b) e
  have e:=Finset.sum_image (f:=fun t:Word 6=>atom t p) (s:=D.group 0) (g:=D.frequency) inj
  unfold planeMarkMass; rw [←e]; simp [atom]

theorem mark_mass_total : (∑ x,D.planeMarkMass x)=(D.nConst:ℤ):=by
  unfold planeMarkMass; rw [Finset.sum_comm]; simp [atom,nConst]
end Binary57.Chart
