import Binary57.FourDimensionalWitt
import Binary57.SixAuxBlockChart
import Binary57.Aux28SingularMarks
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates ExcessEvaluation
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1950000

variable {C:BinaryCode 57} (D:Chart C 6 2)

def grid (p:Plane×Plane):Prop := p.1≠0 ∧ p.2≠0
instance (p:Plane×Plane):Decidable (grid p) := by unfold grid; infer_instance

theorem high_grid : ∀ p:Plane×Plane,wt (block33 p)=4↔grid p := by decide +kernel
theorem missing_six_grid : ∀ p:Plane×Plane,wt (block33 p)≠6 := by decide +kernel

theorem high_grid_card : ((Finset.univ:Finset (Plane×Plane)).filter grid).card=9 := by decide +kernel

structure SixGrid28 (T:ExcessEvaluation D 6) where
  E:Space≃ₗ[F] Word 6
  Q:(Plane×Plane)≃ₗ[F] (Plane×Plane)
  form:∀ x,D.qBase (E x)=WittCoordinates.form x
  weight:∀ x,wt (T.eval (E x))=wt (block33 (Q (x.1.2,x.2)))

theorem six_grid_coordinates (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (T:ExcessEvaluation D 6)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=4)
    (singular:∀ x:T.eval.ker,D.qBase x.val=0) : Nonempty (SixGrid28 D T) := by
  obtain ⟨P,e,sur,ker,law⟩:=T.block33_chart hr dim par
  have zero:∀ x:P.ker,D.qBase x.val=0:=by rw [ker]; exact singular
  obtain ⟨E,Q,q,eval⟩:=D.quotient_witt_four hk ev br hr P sur zero
  refine ⟨⟨E,Q,q,?_⟩⟩
  rintro ⟨⟨k,l⟩,w⟩
  have p:=congrArg wt (law (E ((k,l),w)))
  rw [coordinate_permute_wt,eval k l w] at p
  exact p

namespace SixGrid28
variable {D} {T:ExcessEvaluation D 6} (H:SixGrid28 D T)

theorem signs_in_grid (hr:Module.finrank F (radical C)=2) (hf:full C) (h:ℕ)
    (nz:D.markSum≠0) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x)
    (bits:∀ x,D.signedMarks h x=0 ∨ D.signedMarks h x=1)
    (k l w:Plane) :
    D.signedMarks h (H.E ((k,l),w))=
      if grid (H.Q (l,w)) ∧ dot k l+anis w=0 then 1 else 0 := by
  rw [D.auxiliary28_selected T Q (by decide) hr hf h nz law bits,H.weight,H.form]
  apply if_congr _ rfl rfl
  change wt (block33 (H.Q (l,w)))=6 ∨
    wt (block33 (H.Q (l,w)))=4 ∧ dot k l+anis w=0 ↔
    grid (H.Q (l,w)) ∧ dot k l+anis w=0
  exact (or_iff_right (missing_six_grid _)).trans (and_congr (high_grid _) Iff.rfl)

theorem grid_perpendicular_count (hr:Module.finrank F (radical C)=2) (hf:full C)
    (h:ℕ) (m:D.nConst=2*h+1) (nz:D.markSum≠0) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x)
    (bits:∀ x,D.signedMarks h x=0 ∨ D.signedMarks h x=1) :
    2*((Finset.univ.filter (fun w:Plane=>grid (H.Q (0,w)))).card)+4*((h+1)/2)=18 := by
  let S:Finset (Plane×Plane):=Finset.univ.filter (fun p=>grid (H.Q p))
  have s:S.card=9:=by
    have e: S.map H.Q.toEquiv.toEmbedding=Finset.univ.filter grid:=by
      ext p
      simp only [S,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro ⟨x,h,e⟩
        have r:H.Q x=p:=e
        exact r ▸ h
      · intro h
        obtain ⟨x,rfl⟩:=H.Q.surjective p
        exact ⟨x,h,rfl⟩
    rw [←Finset.card_map H.Q.toEquiv.toEmbedding,e,high_grid_card]
  let Z:=D.signedMarks h
  have tot:(∑ x:Word 6,Z x)=4*((h+1)/2:ℕ):=D.signed_mass h m
  have Y (l w:Plane):
      (∑ k:Plane,Z (H.E ((k,l),w)))=if grid (H.Q (l,w)) ∧ l≠0 then (2:ℤ) else 0 := by
    simp only [Z,H.signs_in_grid hr hf h nz Q law bits]
    by_cases z:grid (H.Q (l,w))
    · have ne:(l,w)≠0:=fun q=>by rw [q,map_zero] at z; exact z.1 rfl
      simp only [z,true_and]
      exact (by decide +kernel : ∀ l w:Plane,(l,w)≠0→
        (∑ k:Plane,if dot k l+anis w=0 then (1:ℤ) else 0)=if l≠0 then 2 else 0) _ _ ne
    · simp [z]
  let f (k:Plane) (p:Plane×Plane):ℤ:=Z (H.E ((k,p.1),p.2))
  have sum:(∑ p:Plane×Plane,∑ k:Plane,f k p)=4*((h+1)/2:ℕ):=by
    have t:=Equiv.sum_comp H.E.toEquiv Z
    rw [tot,Fintype.sum_prod_type,Fintype.sum_prod_type] at t
    rw [Finset.sum_comm]
    have g (k:Plane):(∑ p:Plane×Plane,f k p)=∑ l:Plane,∑ w:Plane,f k (l,w):=Fintype.sum_prod_type _
    simp only [g,f]
    exact t
  have each (p:Plane×Plane):
      (∑ k:Plane,f k p)=if p∈S∧p.1≠0 then 2 else 0:=by
    simpa only [f,S,Finset.mem_filter,Finset.mem_univ,true_and] using Y p.1 p.2
  simp only [each,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at sum
  have e: (Finset.univ.filter (fun p=>p∈S ∧ p.1≠0))=S.filter (fun p=>p.1≠0):=by ext p; simp
  rw [e] at sum
  have c:=Finset.card_filter_add_card_filter_not (s:=S) (fun p:Plane×Plane=>p.1=0)
  let b:Plane↪Plane×Plane:=⟨fun w=>(0,w),fun _ _ h=>congrArg Prod.snd h⟩
  have eq:(Finset.univ.filter (fun w:Plane=>grid (H.Q (0,w)))).map b=
      S.filter (fun p=>p.1=0):=by
    ext p
    obtain ⟨l,w⟩:=p
    simp only [S,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,z,t⟩
      change ((0:Plane),x)=(l,w) at t
      cases t
      exact ⟨z,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨w,z,rfl⟩
  change (S.filter (fun p=>p.1=0)).card+(S.filter (fun p=>p.1≠0)).card=S.card at c
  rw [←eq,Finset.card_map,s] at c
  omega

end SixGrid28
end Binary57.Chart
