import Binary57.NineTwoCut
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000
variable {C:BinaryCode 57} (D:Chart C 6 2)

noncomputable def secParity (x:Word 6):F:=heightParity (D.word x 0).val
def spike4 (x:Word 4):F:=if x=0 then 1 else 0

theorem nine_fourth_slice (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=9)
    (G H:GoodPoint D) (E:(Word 2×Word 4)≃ₗ[F] Word 6)
    (eG:E (xy,0)=G.z) (eH:E (yy,0)=H.z)
    (law:∀ p w,D.qBase (E (p,w))=anis p+hyp4 w) :
    (∀ (p:Word 2) (w:Word 4),p≠both2→D.secParity (E (p,w))=spike4 w) ∧
    ∃ r:Word 4,∃ c:F,∀ w:Word 4,
      D.secParity (E (both2,w))=spike4 w+hyp4 w+dot w r+c := by
  have B:=D.anis_split_pair ev E law
  have bound (p:Word 2) (w:Word 4) (pn:p≠both2):
      D.secParity (E (p,w))=spike4 w := by
    rcases (by decide : ∀ p:Word 2,p≠both2→p=0 ∨ p=xy ∨ p=yy) p pn with rfl|rfl|rfl
    · have zero:D.quotientPair G.z (E (0,w))=0:=by
        rw [←eG,B]
        exact (by decide : ∀ w:Word 4,qPair xy 0+wPair 0 w=0) w
      have v:=G.full_shortened hk hd ev (by omega) (Or.inr m) (E (0,w)) 0 zero
      have a:E (0,w)=0 ↔ w=0:=by
        rw [E.map_eq_zero_iff]
        exact ⟨congrArg Prod.snd,fun z=>by rw [z]; rfl⟩
      have b:E (0,w)≠G.z:=by
        rw [←eG]; intro q
        exact (by decide : (0:Word 2)≠xy) (congrArg Prod.fst (E.injective q))
      simpa only [secParity,spike4,a,b,or_false] using v
    · have zero:D.quotientPair G.z (E (xy,w))=0:=by
        rw [←eG,B]; exact (by decide : ∀ w:Word 4,qPair xy xy+wPair 0 w=0) w
      have v:=G.full_shortened hk hd ev (by omega) (Or.inr m) (E (xy,w)) 0 zero
      have a:E (xy,w)≠0:=fun t=>(by decide : xy≠0) (congrArg Prod.fst (E.map_eq_zero_iff.mp t))
      have b:E (xy,w)=G.z ↔ w=0:=by
        rw [←eG,E.injective.eq_iff]
        exact ⟨congrArg Prod.snd,fun z=>by rw [z]⟩
      simpa only [secParity,spike4,a,false_or,b] using v
    · have zero:D.quotientPair H.z (E (yy,w))=0:=by
        rw [←eH,B]; exact (by decide : ∀ w:Word 4,qPair yy yy+wPair 0 w=0) w
      have v:=H.full_shortened hk hd ev (by omega) (Or.inr m) (E (yy,w)) 0 zero
      have a:E (yy,w)≠0:=fun t=>(by decide : yy≠0) (congrArg Prod.fst (E.map_eq_zero_iff.mp t))
      have b:E (yy,w)=H.z ↔ w=0:=by
        rw [←eH,E.injective.eq_iff]
        exact ⟨congrArg Prod.snd,fun z=>by rw [z]⟩
      simpa only [secParity,spike4,a,false_or,b] using v
  refine ⟨bound,?_⟩
  let f:=fun w:Word 4=>D.secParity (E (both2,w))-spike4 w
  let t:=(D.sectionL.comp E.toLinearMap)
  let heightF:=fun x:C=>heightParity x.val
  let mix: C→F:=diff (t (yy,0)) (diff (t (xy,0)) heightF)
  have val (w:Word 4):f w=mix (t (0,w)):=by
    have a0:t (0,w)+t (xy,0)=t (xy,w):=by rw [←map_add]; simp
    have b0:t (0,w)+t (yy,0)=t (yy,w):=by rw [←map_add]; simp
    have c0:t (0,w)+t (yy,0)+t (xy,0)=t (both2,w):=by
      rw [b0,←map_add,show ((yy,w)+(xy,0):Word 2×Word 4)=(both2,w) by simp [both2,add_comm]]
    unfold mix
    rw [diff,diff,diff,a0]
    rw [show t (0,w)+t (yy,0)+t (xy,0)=t (both2,w) from c0,b0]
    have msec (p:Word 2):heightF (t (p,w))=D.secParity (E (p,w)):=rfl
    simp only [msec,bound 0 w (by decide),bound xy w (by decide),bound yy w (by decide),f]
    ring
  have polar (u v:Word 4) : ∀ w:Word 4,diff v (diff u f) w=wPair u v := by
    intro w
    have ds (a b:Word 4):t (0,a+b)=t (0,a)+t (0,b):=by rw [←map_add]; simp
    have wForm (a c:Word 2) (b d:Word 4):
        dot (t (a,b)).val (t (c,d)).val=qPair a c+wPair b d:=by
      change D.quotientPair (E (c,d)) (E (a,b))=_
      exact (dot_comm _ _).trans (B _ _ _ _)
    have d:=fourth_polarization ev (t (xy,0)) (t (yy,0)) (t (0,u)) (t (0,v)) (t (0,w))
    simp only [wForm] at d
    have wzero (u:Word 4):wPair 0 u=0:= (by decide : ∀ u:Word 4,wPair 0 u=0) u
    have e:∀ p:Word 2,qPair p 0=0:=by decide
    simp only [wzero,e,show qPair xy yy=1 by decide,zero_add,add_zero,zero_mul,one_mul] at d
    change diff (t (0,v)) (diff (t (0,u)) mix) (t (0,w))=_ at d
    simp only [diff,val,ds] 
    simpa only [diff] using d
  let g:=fun w=>f w-hyp4 w
  have dg:degreeLE 1 g:=by
    intro u v w
    have p:=polar u v w
    have q:diff v (diff u hyp4) w=wPair u v:=
      (by decide +kernel : ∀ u v w:Word 4,diff v (diff u hyp4) w=wPair u v) u v w
    simp only [diff,g] at p q ⊢
    linear_combination p-q
  obtain ⟨r,h⟩:=Binary60.affine_character dg
  refine ⟨r,g 0,fun w=>?_⟩
  have e:=h w
  change D.secParity (E (both2,w))-spike4 w-hyp4 w=dot w r+g 0 at e
  linear_combination e
end Binary57.Chart
