import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card

namespace Binary57.GraphPath
open scoped symmDiff
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {V:Type*} [DecidableEq V]

private theorem pair_with_end (A:Finset V) (n:A.card=2) (x:V) (hx:x∈A):
    ∃ y:V,x≠y ∧ A={x,y} := by
  obtain ⟨a,b,ab,r⟩:=Finset.card_eq_two.mp n
  rw [r,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,ab,r⟩
  · exact ⟨a,ab.symm,r.trans (Finset.pair_comm _ _)⟩

private theorem cannot_be_axis (A B C:Finset V) (x y:V)
    (d:B≠C) (r:(A ∆ B) ∆ C={x,y}) : A≠{x,y} := by
  intro h
  apply d
  ext t
  have e:=Finset.ext_iff.mp r t
  rw [h,Finset.mem_symmDiff,Finset.mem_symmDiff] at e
  tauto

private theorem third_edge {x y a b c:Prop}
    (xy:¬(x∧y)) (xa:¬(x∧a)) (xb:¬(x∧b))
    (ya:¬(y∧a)) (yb:¬(y∧b)) (ab:¬(a∧b))
    (h:(((x∨a) ∧ ¬(y∨b) ∨ (y∨b) ∧ ¬(x∨a)) ∧ ¬c ∨
       c ∧ ¬((x∨a) ∧ ¬(y∨b) ∨ (y∨b) ∧ ¬(x∨a))) ↔ x∨y) :
    c ↔ a∨b := by tauto

private theorem cannot_repeat_middle {x y a c:Prop}
    (xy:¬(x∧y)) (xa:¬(x∧a)) (ya:¬(y∧a))
    (h:(((x∨a) ∧ ¬(y∨a) ∨ (y∨a) ∧ ¬(x∨a)) ∧ ¬c ∨
       c ∧ ¬((x∨a) ∧ ¬(y∨a) ∨ (y∨a) ∧ ¬(x∨a))) ↔ x∨y) :
    ¬c := by tauto

private theorem ordered_path (A B C:Finset V) (x y:V) (xy:x≠y)
    (nA:A.card=2) (nB:B.card=2) (nC:C.card=2)
    (dAB:A≠B) (dAC:A≠C) (dBC:B≠C)
    (hx:x∈A) (hy:y∈B) (r:(A ∆ B) ∆ C={x,y}) :
    ∃ a b:V,a≠b ∧ a≠x ∧ a≠y ∧ b≠x ∧ b≠y ∧
      A={x,a} ∧ B={y,b} ∧ C={a,b} := by
  have perm (P Q R:Finset V) (t:V):
      t∈(P ∆ Q) ∆ R ↔ t∈(Q ∆ R) ∆ P := by
    simp only [Finset.mem_symmDiff]
    tauto
  have eqB:(B ∆ C) ∆ A={x,y}:=Finset.ext (fun t=>(perm A B C t).symm.trans (Finset.ext_iff.mp r t))
  obtain ⟨a,ax,ea⟩:=pair_with_end A nA x hx
  obtain ⟨b,by',eb⟩:=pair_with_end B nB y hy
  have ay:a≠y:=fun h=>cannot_be_axis A B C x y dBC r (h ▸ ea)
  have bx:b≠x:=fun h=>cannot_be_axis B C A x y dAC.symm eqB
    ((h ▸ eb).trans (Finset.pair_comm _ _))
  have cEq:C={a,b}:=by
    ext t
    have e:=Finset.ext_iff.mp r t
    rw [ea,eb] at e
    simp only [Finset.mem_symmDiff,Finset.mem_insert,Finset.mem_singleton] at e ⊢
    by_cases ab:a=b
    · have falseC:∀ z:V,z∉C:=by
        intro z
        have zE:=Finset.ext_iff.mp r z
        rw [ea,eb,ab] at zE
        simp only [Finset.mem_symmDiff,Finset.mem_insert,Finset.mem_singleton] at zE
        have h1:¬(z=x ∧ z=y):=fun h=>xy (h.1.symm.trans h.2)
        have h2:¬(z=x ∧ z=b):=fun h=>bx (h.2.symm.trans h.1)
        have h3:¬(z=y ∧ z=b):=fun h=>by' (h.1.symm.trans h.2)
        exact cannot_repeat_middle h1 h2 h3 zE
      have empty:C=∅:=Finset.eq_empty_iff_forall_notMem.mpr falseC
      rw [empty,Finset.card_empty] at nC
      omega
    · have h1:¬(t=x ∧ t=y):=fun h=>xy (h.1.symm.trans h.2)
      have h2:¬(t=x ∧ t=a):=fun h=>ax (h.1.symm.trans h.2)
      have h3:¬(t=x ∧ t=b):=fun h=>bx (h.2.symm.trans h.1)
      have h4:¬(t=y ∧ t=a):=fun h=>ay (h.2.symm.trans h.1)
      have h5:¬(t=y ∧ t=b):=fun h=>by' (h.1.symm.trans h.2)
      have h6:¬(t=a ∧ t=b):=fun h=>ab (h.1.symm.trans h.2)
      exact third_edge h1 h2 h3 h4 h5 h6 e
  have ab:a≠b:=by
    intro h
    rw [cEq,h,Finset.pair_eq_singleton,Finset.card_singleton] at nC
    omega
  exact ⟨a,b,ab,ax.symm,ay,bx,by'.symm,ea,eb,cEq⟩

 

theorem three_edge_path (A B C:Finset V) (x y:V) (xy:x≠y)
    (nA:A.card=2) (nB:B.card=2) (nC:C.card=2)
    (dAB:A≠B) (dAC:A≠C) (dBC:B≠C)
    (r:(A ∆ B) ∆ C={x,y}) :
    ∃ a b:V,a≠b ∧ a≠x ∧ a≠y ∧ b≠x ∧ b≠y ∧
      List.Perm [A,B,C] [{x,a},{y,b},{a,b}] := by
  have unordered (t:V): t∈(A ∆ B) ∆ C ↔ t=x ∨ t=y:=by
    rw [r,Finset.mem_insert,Finset.mem_singleton]
  have member (t:V) (ht:t=x ∨ t=y):t∈A ∨ t∈B ∨ t∈C:=by
    have h:=(unordered t).mpr ht
    simp only [Finset.mem_symmDiff] at h
    tauto
  have noboth (D:Finset V) (sz:D.card=2) (a:x∈D) (b:y∈D):D={x,y}:=by
    apply (Finset.eq_of_subset_of_card_le (s:={x,y}) (t:=D) ?_ ?_).symm
    · intro j h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> assumption
    · rw [sz,Finset.card_pair xy]
  have equiv (P Q R:Finset V) (q:(A ∆ B) ∆ C={x,y})
      (t:∀ j:V,j∈(P ∆ Q) ∆ R↔j∈(A ∆ B) ∆ C):(P ∆ Q) ∆ R={x,y}:=
    Finset.ext (fun j=>(t j).trans (Finset.ext_iff.mp q j))
  have orderB:(B ∆ C) ∆ A={x,y}:=equiv B C A r (fun _=>by simp only [Finset.mem_symmDiff]; tauto)
  have orderC:(C ∆ A) ∆ B={x,y}:=equiv C A B r (fun _=>by simp only [Finset.mem_symmDiff]; tauto)
  have caseA:¬(x∈A ∧ y∈A):=fun h=>cannot_be_axis A B C x y dBC r (noboth A nA h.1 h.2)
  have caseB:¬(x∈B ∧ y∈B):=fun h=>cannot_be_axis B C A x y dAC.symm orderB (noboth B nB h.1 h.2)
  have caseC:¬(x∈C ∧ y∈C):=fun h=>cannot_be_axis C A B x y dAB orderC (noboth C nC h.1 h.2)
  have order (P Q R:Finset V)
      (np:P.card=2) (nq:Q.card=2) (nr:R.card=2) (pq:P≠Q) (pr:P≠R) (qr:Q≠R)
      (xp:x∈P) (yq:y∈Q) (pqr:List.Perm [A,B,C] [P,Q,R])
      (m:(P ∆ Q) ∆ R={x,y}) : ∃ a b:V,a≠b ∧ a≠x ∧ a≠y ∧ b≠x ∧ b≠y ∧
        List.Perm [A,B,C] [{x,a},{y,b},{a,b}] := by
    obtain ⟨a,b,ab,ax,ay,bx,by',t,u,v⟩:=ordered_path P Q R x y xy np nq nr pq pr qr xp yq m
    rw [t,u,v] at pqr
    exact ⟨a,b,ab,ax,ay,bx,by',pqr⟩
  rcases member x (Or.inl rfl) with hA|hB|hC <;>
    rcases member y (Or.inr rfl) with kA|kB|kC
  · exact (caseA ⟨hA,kA⟩).elim
  · exact order A B C nA nB nC dAB dAC dBC hA kB (List.Perm.refl _) r
  · exact order A C B nA nC nB dAC dAB dBC.symm hA kC
      (.cons A (.swap C B [])) (equiv A C B r (fun _=>by simp only [Finset.mem_symmDiff]; tauto))
  · exact order B A C nB nA nC dAB.symm dBC dAC hB kA
      (.swap B A [C]) (equiv B A C r (fun _=>by simp only [Finset.mem_symmDiff]; tauto))
  · exact (caseB ⟨hB,kB⟩).elim
  · exact order B C A nB nC nA dBC dAB.symm dAC.symm hB kC
      (List.Perm.trans (.swap B A [C]) (.cons B (.swap C A []))) orderB
  · exact order C A B nC nA nB dAC.symm dBC.symm dAB hC kA
      (List.Perm.trans (.cons A (.swap C B [])) (.swap C A [B])) orderC
  · exact order C B A nC nB nA dBC.symm dAC.symm dAB.symm hC kB
      (List.Perm.trans (.swap B A [C]) (List.Perm.trans (.cons B (.swap C A [])) (.swap C B [A])))
      (equiv C B A r (fun _=>by simp only [Finset.mem_symmDiff]; tauto))
  · exact (caseC ⟨hC,kC⟩).elim

end Binary57.GraphPath
