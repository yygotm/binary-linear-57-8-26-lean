import Binary57.SixAuxWittChart
namespace Binary57.Chart.SixGrid28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2150000

def axesCoordinates : (Plane×Plane)≃ₗ[F] (Plane×Plane) where
  toFun p:=(![p.2 0,p.1 0],![p.2 1,p.1 1])
  invFun q:=(![q.1 1,q.2 1],![q.1 0,q.2 0])
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel
  map_add' p q:=by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
  map_smul' a p:=by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

theorem plane_extend (a:Plane) (na:a≠0) :
    ∃ E:Plane≃ₗ[F] Plane,E (unit 2 0)=a := by
  have h:∃ b:Plane,b≠0 ∧ b≠a:=(by decide : ∀ a:Plane,a≠0→∃ b:Plane,b≠0 ∧ b≠a) a na
  obtain ⟨b,nb,ab⟩:=h
  let P:=pairSpan a b
  have inj:Function.Injective P:=pairSpan_injective a b na nb (Ne.symm ab)
  refine ⟨LinearEquiv.ofBijective P ⟨inj,Finite.surjective_of_injective inj⟩,?_⟩
  change pairSpan a b (unit 2 0)=a
  simp [pairSpan,unit,Pi.single_apply]

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixGrid28 D T)

theorem two_axes
    (d:((Finset.univ.filter (fun w:Plane=>grid (H.Q (0,w)))).card)=1):
    ∃ u v:Plane, u≠0 ∧ v≠0 ∧ u≠v ∧ (H.Q (0,u)).2=0 ∧ (H.Q (0,v)).1=0 :=by
  obtain ⟨g,hg⟩:=Finset.card_eq_one.mp d
  have eq (w:Plane):grid (H.Q (0,w))↔w=g:=by
    have w':w∈(Finset.univ.filter (fun w:Plane=>grid (H.Q (0,w))))↔w=g:=by rw [hg,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using w'
  have ng:g≠0:=by
    intro e
    have f: grid (H.Q (0,g)):=(eq _).mpr rfl
    rw [e,show ((0:Plane),(0:Plane))=0 from rfl,map_zero] at f
    exact f.1 rfl
  obtain ⟨u,nu,ug⟩:∃ w:Plane,w≠0 ∧ w≠g:=
    (by decide : ∀ g:Plane,g≠0→∃ w:Plane,w≠0 ∧ w≠g) _ ng
  let v:=u+g
  have nv:v≠0:=fun h=>ug ((add_eq_zero_iff_eq _ _).mp h)
  have vg:v≠g:=by
    intro h
    exact nu (add_right_cancel (h.trans (zero_add g).symm))
  have uv:u≠v:=by
    intro h
    exact ng (add_left_cancel (h.symm.trans (add_zero u).symm))
  have gsum:u+v=g:=by
    change u+(u+g)=g
    rw [←add_assoc]
    have z:u+u=0:=by funext i; exact CharTwo.add_self_eq_zero _
    rw [z,zero_add]
  have hsum:H.Q (0,u)+H.Q (0,v)=H.Q (0,g):=by
    rw [←map_add]
    change H.Q (0+0,u+v)=_
    rw [zero_add,gsum]
  have uZ: (H.Q (0,u)).1=0 ∨ (H.Q (0,u)).2=0:=by
    contrapose! ug
    exact (eq _).mp ug
  have vZ: (H.Q (0,v)).1=0 ∨ (H.Q (0,v)).2=0:=by
    contrapose! vg
    exact (eq _).mp vg
  have gz:grid (H.Q (0,g)):=(eq _).mpr rfl
  have hn₁:¬((H.Q (0,u)).1=0 ∧ (H.Q (0,v)).1=0):=by
    rintro ⟨a,b⟩
    have t:=congrArg Prod.fst hsum
    rw [Prod.fst_add,a,b,zero_add] at t
    exact gz.1 t.symm
  have hn₂:¬((H.Q (0,u)).2=0 ∧ (H.Q (0,v)).2=0):=by
    rintro ⟨a,b⟩
    have t:=congrArg Prod.snd hsum
    rw [Prod.snd_add,a,b,zero_add] at t
    exact gz.2 t.symm
  rcases uZ with a|a <;> rcases vZ with b|b
  · exact (hn₁ ⟨a,b⟩).elim
  · exact ⟨v,u,nv,nu,Ne.symm uv,b,a⟩
  · exact ⟨u,v,nu,nv,uv,a,b⟩
  · exact (hn₂ ⟨a,b⟩).elim

theorem axes_normal
    (d:((Finset.univ.filter (fun w:Plane=>grid (H.Q (0,w)))).card)=1):
    ∃ E:Space≃ₗ[F] Word 6,(∀ x,D.qBase (E x)=WittCoordinates.form x) ∧
      (∀ x,wt (T.eval (E x))≠6) ∧
      ∀ k l w:Plane,wt (T.eval (E ((k,l),w)))=4↔grid (axesCoordinates (l,w)) :=by
  obtain ⟨u,v,un,vn,uv,uy,vx⟩:=H.two_axes d
  have ux:(H.Q (0,u)).1≠0:=by
    intro e
    have z:H.Q (0,u)=0:=Prod.ext e uy
    exact un (congrArg Prod.snd (H.Q.map_eq_zero_iff.mp z))
  have vy:(H.Q (0,v)).2≠0:=by
    intro e
    have z:H.Q (0,v)=0:=Prod.ext vx e
    exact vn (congrArg Prod.snd (H.Q.map_eq_zero_iff.mp z))
  obtain ⟨A,a⟩:=plane_extend _ ux
  obtain ⟨B,b⟩:=plane_extend _ vy
  let P:=axesCoordinates.trans ((A.prodCongr B).trans H.Q.symm)
  have fixed (w:Plane):(P (0,w)).1=0:=by
    have ax (w:Plane):axesCoordinates (0,w)=(w 0 • unit 2 0,w 1 • unit 2 0):=
      (by decide : ∀ w:Plane,axesCoordinates (0,w)=(w 0 • unit 2 0,w 1 • unit 2 0)) w
    have eq: P (0,w)=(0,w 0 • u+w 1 • v) := by
      apply H.Q.injective
      change H.Q (H.Q.symm ((A.prodCongr B) (axesCoordinates (0,w))))=_
      rw [H.Q.apply_symm_apply,ax]
      have rhs:((0:Plane),w 0 • u+w 1 • v)=w 0 • (0,u)+w 1 • (0,v):=by simp
      rw [rhs,map_add,map_smul,map_smul]
      apply Prod.ext
      · change A (w 0 • unit 2 0)=w 0 • (H.Q (0,u)).1+w 1 • (H.Q (0,v)).1
        rw [map_smul,a,vx,smul_zero,add_zero]
      · change B (w 1 • unit 2 0)=w 0 • (H.Q (0,u)).2+w 1 • (H.Q (0,v)).2
        rw [map_smul,b,uy,smul_zero,zero_add]
    exact congrArg Prod.fst eq
  obtain ⟨R,rq,rP⟩:=lift_quotient P fixed
  let E:=R.trans H.E
  have wtEq (k l w:Plane):wt (T.eval (E ((k,l),w)))=
      wt (ExcessEvaluation.block33 ((A.prodCongr B) (axesCoordinates (l,w)))) := by
    change wt (T.eval (H.E (R ((k,l),w))))=_
    rw [H.weight,rP]
    change wt (ExcessEvaluation.block33 (H.Q (H.Q.symm ((A.prodCongr B) (axesCoordinates (l,w))))))=_
    rw [H.Q.apply_symm_apply]
  exact ⟨E,fun ⟨⟨k,l⟩,w⟩=>(H.form (R ((k,l),w))).trans (rq k l w),
    fun ⟨⟨k,l⟩,w⟩=>by rw [wtEq]; exact missing_six_grid _,fun k l w=>by
      rw [wtEq,high_grid]
      exact and_congr (not_congr A.map_eq_zero_iff) (not_congr B.map_eq_zero_iff)⟩

end Binary57.Chart.SixGrid28
