import Binary57.OrthogonalProduct
namespace Binary57.Isotropic
open BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000

variable {V:Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def pairSpan (a b:V):Word 2→ₗ[F] V:=
  (LinearMap.proj (0:Fin 2)).smulRight a+(LinearMap.proj (1:Fin 2)).smulRight b

theorem pairSpan_injective (a b:V) (na:a≠0) (nb:b≠0) (ab:a≠b) :
    Function.Injective (pairSpan a b) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p e
  change p 0 • a+p 1 • b=0 at e
  rcases Binary60.Low.bitCases (p 0) with h|h <;>
    rcases Binary60.Low.bitCases (p 1) with j|j
  · funext i
    fin_cases i
    · exact h
    · exact j
  · rw [h,j,zero_smul,one_smul,zero_add] at e
    exact (nb e).elim
  · rw [h,j,one_smul,zero_smul,add_zero] at e
    exact (na e).elim
  · rw [h,j,one_smul,one_smul] at e
    have d:a=b:=by
      have z:b+b=0:=by
        calc
          b+b=(1:F) • b+1 • b:=by simp
          _=(1+1:F) • b:=(add_smul _ _ _).symm
          _=0:=by rw [CharTwo.add_self_eq_zero,zero_smul]
      exact add_right_cancel (e.trans z.symm)
    exact (ab d).elim

 

theorem singular_duals (B:DualPair V) (sym:∀ a b,B a b=B b a) (alt:∀ a,B a a=0)
    (non:Function.Injective B) (q:V→F)
    (qa:∀ a b,q (a+b)=q a+q b+B a b) (q0:q 0=0)
    (a b:V) (an:a≠0) (bn:b≠0) (ab:a≠b)
    (a0:q a=0) (b0:q b=0) (o:B a b=0) :
    ∃ u v:V,q u=0 ∧ q v=0 ∧
      B a u=1 ∧ B b u=0 ∧ B a v=0 ∧ B b v=1 ∧ B u v=0 := by
  let U:=pairSpan a b
  have U0:U (unit 2 0)=a:=by
    change (unit 2 0) 0 • a+(unit 2 0) 1 • b=a
    simp [unit,Pi.single_apply]
  have U1:U (unit 2 1)=b:=by
    change (unit 2 1) 0 • a+(unit 2 1) 1 • b=b
    simp [unit,Pi.single_apply]
  have sur:=eval_onto B U sym non (pairSpan_injective a b an bn ab)
  obtain ⟨x,xlaw⟩:=sur (unit 2 0)
  obtain ⟨y,ylaw⟩:=sur (unit 2 1)
  have ax:B a x=1:=by
    have r:=congrFun xlaw 0
    change B (U (unit 2 0)) x=(unit 2 0) 0 at r
    simpa only [U0,show (unit 2 0) 0=1 by decide] using r
  have bx:B b x=0:=by
    have r:=congrFun xlaw 1
    change B (U (unit 2 1)) x=(unit 2 0) 1 at r
    simpa only [U1,show (unit 2 0) 1=0 by decide] using r
  have ay:B a y=0:=by
    have r:=congrFun ylaw 0
    change B (U (unit 2 0)) y=(unit 2 1) 0 at r
    simpa only [U0,show (unit 2 1) 0=0 by decide] using r
  have by':B b y=1:=by
    have r:=congrFun ylaw 1
    change B (U (unit 2 1)) y=(unit 2 1) 1 at r
    simpa only [U1,show (unit 2 1) 1=1 by decide] using r
  have toggle (z k:V) (t:F) (k0:q k=0):q (z+t • k)=q z+t*B z k:=by
    rcases Binary60.Low.bitCases t with h|h <;> rw [h]
    · rw [zero_smul,add_zero,zero_mul,add_zero]
    · rw [one_smul,qa,k0,add_zero,one_mul]
  let u:=x+q x • a
  let w:=y+q y • b
  have u0:q u=0:=by
    unfold u
    rw [toggle _ _ _ a0,sym x a,ax,mul_one,CharTwo.add_self_eq_zero]
  have w0:q w=0:=by
    unfold w
    rw [toggle _ _ _ b0,sym y b,by',mul_one,CharTwo.add_self_eq_zero]
  have au:B a u=1:=by simp [u,map_add,map_smul,alt,ax]
  have bu:B b u=0:=by simp [u,map_add,map_smul,sym b a,o,bx]
  have aw:B a w=0:=by simp [w,map_add,map_smul,o,ay]
  have bw:B b w=1:=by simp [w,map_add,map_smul,alt,by']
  let v:=w+B u w • a
  have v0:q v=0:=by
    unfold v
    rw [toggle _ _ _ a0,w0,sym w a,aw,mul_zero,add_zero]
  have av:B a v=0:=by simp [v,map_add,map_smul,alt,aw]
  have bv:B b v=1:=by simp [v,map_add,map_smul,sym b a,o,bw]
  have uv:B u v=0:=by simp [v,map_add,map_smul,sym u a,au,CharTwo.add_self_eq_zero]
  exact ⟨u,v,u0,v0,au,bu,av,bv,uv⟩

end Binary57.Isotropic
