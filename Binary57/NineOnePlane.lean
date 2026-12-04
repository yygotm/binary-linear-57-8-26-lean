import Binary57.NineFourthSlice
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem anisotropic_partner (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (a:Word 6) (qa:D.qBase a=1):
    ∃ b:Word 6,D.qBase b=1 ∧ D.quotientPair a b=1 := by
  obtain ⟨E,q⟩:=D.model_coordinates hk ev hr true br
  obtain ⟨x,rfl⟩:=E.surjective a
  rw [q] at qa
  have underlying : ∀ x:Word 6,planeModel true x=1→
      ∃ y:Word 6,planeModel true y=1 ∧ stdPair 3 0 x y=1 := by decide +kernel
  obtain ⟨y,hy,e⟩:=underlying x qa
  refine ⟨E y,(q y).trans hy,?_⟩
  have Eq:=q (x+y)
  rw [map_add,D.base_add_symm ev,q,q,model_add true] at Eq
  exact (add_left_cancel Eq).trans e

theorem nine_one_plane (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) (one:(nonsing C).card=1) :
    ∃ (G:GoodPoint D) (E:(Word 2×Word 4)≃ₗ[F] Word 6),
    E (xy,0)=G.z ∧ nonsing C={G.p} ∧
    (∀ p w,D.qBase (E (p,w))=anis p+hyp4 w) ∧
    (∀ (p:Word 2) (w:Word 4),p=0 ∨ p=xy →
       ∀ r:Word 2,heightParity (D.word (E (p,w)) r).val=spike4 w) := by
  obtain ⟨i,at1⟩:=Finset.card_eq_one.mp one
  have mi:i∈nonsing C:=by rw [at1]; simp
  obtain ⟨G,gi⟩:=D.goodPoint_at hk hd ev hf hi top (by omega) i mi
  obtain ⟨b,q,pair⟩:=D.anisotropic_partner hk ev br hr G.z G.one
  obtain ⟨E,eG,eH,law⟩:=D.anisotropic_split4 hk ev br hr G.z b G.one q pair
  change E (xy,0)=G.z at eG
  refine ⟨G,E,eG,by rwa [gi],law,fun p w cond r=>?_⟩
  have B:=D.anis_split_pair ev E law
  have orth:D.quotientPair G.z (E (p,w))=0:=by
    rw [←eG,B]
    rcases cond with rfl|rfl
    · exact (by decide +kernel : ∀ w:Word 4,qPair xy 0+wPair 0 w=0) w
    · exact (by decide +kernel : ∀ w:Word 4,qPair xy xy+wPair 0 w=0) w
  have h:=G.full_shortened hk hd ev (by omega) (Or.inr m) (E (p,w)) r orth
  have h0:E (p,w)=0 ↔ (p=0 ∧ w=0) := by rw [E.map_eq_zero_iff]; exact Prod.mk_eq_zero
  have h1:E (p,w)=G.z ↔ p=xy ∧ w=0 := by rw [←eG,E.injective.eq_iff,Prod.mk.injEq]
  rcases cond with rfl|rfl
  · simpa only [h0,h1,true_and,show (0:Word 2)≠xy by decide,false_and,or_false,spike4] using h
  · simpa only [h0,h1,true_and,show xy≠(0:Word 2) by decide,false_and,false_or,spike4] using h

end Binary57.Chart
