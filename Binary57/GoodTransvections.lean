import Binary57.GoodSet
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57}

def trans (c x:C):C:=x+(dot x.val c.val) • c
def Preserves (f:C→F) (c:C):Prop:=∀ x,f (trans c x)=f x

theorem shift_for_goods (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0) :
    ∃ h:C,∀ c∈goods C,dot h.val c.val=1:=by
  obtain ⟨j⟩:Nonempty (M ≃ₗ[F] C):=FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun];exact hk.symm)
  have inj:Function.Injective (Marks.polarMap C):=LinearMap.ker_eq_bot.mp ((polar_ker C).trans (Submodule.finrank_eq_zero.mp hr))
  have sur:Function.Surjective (Marks.polarMap C):=LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (by rw [LinearMap.finrank_range_of_inj inj,Subspace.dual_finrank_eq]))
  obtain ⟨h,rep⟩:=sur (evalHalf j ev)
  refine ⟨h,fun c gc=>?_⟩
  have a:=DFunLike.congr_fun rep c
  change dot c.val h.val=evalHalf j ev c at a
  exact (dot_comm _ _).trans (a.trans (good_on_half hk ev hr j c (in_goods gc)))

theorem shifted_preserves (ev:∀ x:C,2∣wt x.val) {h c:C} (g:GoodWord c) (one:dot h.val c.val=1):
    Preserves (fun x:C=>heightParity (x+h).val) c:=by
  intro x; obtain ⟨_,p,rep,good⟩:=g
  rcases Binary60.Low.bitCases (dot x.val c.val) with k|k
  · simp only [trans,k,zero_smul,add_zero]
  · have n:(x+h).val p=0:=by rw [←rep,Submodule.coe_add,dot_add_left,k,one]; decide
    simpa only [trans,k,one_smul,add_right_comm x c h] using good.2 (x+h) n

theorem trans_invol (ev:∀ x:C,2∣wt x.val) (c x:C):trans c (trans c x)=x:=by
  rcases Binary60.Low.bitCases (dot x.val c.val) with k|k
  · simp only [trans,k,zero_smul,add_zero]
  · simp only [trans,k,one_smul,Submodule.coe_add,dot_add_left,Symplectic.alternating ev c,add_zero,add_assoc]
    have tw:c+c=0:=by apply Subtype.ext; funext i;exact (by decide : ∀ v:F,v+v=0) (c.val i)
    rw [tw,add_zero]

theorem trans_conjugate (ev:∀ x:C,2∣wt x.val) {c d:C} (cd:dot c.val d.val=1) (x:C):
    trans c (trans d (trans c x))=trans (c+d) x:=by
  have dc:dot d.val c.val=1:=(dot_comm _ _).trans cd
  have tw (v:C):v+v=0:=by apply Subtype.ext; funext i; exact (by decide : ∀ t:F,t+t=0) (v.val i)
  rcases Binary60.Low.bitCases (dot x.val c.val) with a|a <;> rcases Binary60.Low.bitCases (dot x.val d.val) with b|b <;>
    simp only [trans,Submodule.coe_add,dot_add_left,dot_add_right,a,b,cd,dc,Symplectic.alternating ev,
      show (1:F)+1=0 by decide,add_zero,zero_add,one_smul,zero_smul,Submodule.coe_zero] <;>
    first | rfl | (rw [add_assoc,tw,add_zero]) | (rw [add_right_comm x c d,add_assoc,tw,add_zero]) | abel

theorem preserves_sum (ev:∀ x:C,2∣wt x.val) {f:C→F} {c d:C} (gc:Preserves f c) (gd:Preserves f d)
    (cd:dot c.val d.val=1):Preserves f (c+d):=by
  intro x; rw [←trans_conjugate ev cd,gc,gd,gc]
end Binary57.Marks
