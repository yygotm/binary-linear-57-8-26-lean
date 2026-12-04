import Binary57.NineAux24RankFive
import Binary57.PlaneDualAxes
import Binary57.NineSingularModelOrbit
import Binary57.FamilyNine02Close
import Binary57.FamilyNine03Close
namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates LocalPrices
open EightEven NineSing28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

def q5 (x:Word 6):F :=
  let p:=wittBits x
  anis p.1.1+anis p.1.2+anis p.2

def extra5 (bit:Bool) (x:Word 6):ℤ:=
  let p:=wittBits x
  let z:F:=if bit then p.1.2 0 else 0
  let w:ℕ:=(if p.1.1=0 then 4*(z+p.2 1).val else 2)+(if p.1.2=0 then 0 else 2)
  (w:ℤ)-2*(q5 x).val-(if p.2=0 then 4*(dot p.1.1 p.1.2+z).val else 2)+
    (if p=((0,0),unit 2 0) then 4 else 0)

def marks5 (bit:Bool):Finset (Word 6):=
  Finset.univ.filter (fun x=>x≠0 ∧ extra5 bit x=4)

theorem fixed5_zero :
    (∀ x:Word 6,FamilyNine02.data.form x=q5 x) ∧
    (∀ x≠0,FamilyNine02.data.mass x=FamilyNine02.data.geometricHeight (marks5 false) x):=by decide +kernel

theorem fixed5_one :
    (∀ x:Word 6,FamilyNine03.data.form x=q5 x) ∧
    (∀ x≠0,FamilyNine03.data.mass x=FamilyNine03.data.geometricHeight (marks5 true) x):=by decide +kernel

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 7}
  {L:Submodule F (Word 6)} {Q:L→F} (H:RankFiveChart D T L Q)

include H in
theorem no_rank_five_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9) (cap:∀ x:C,wt x.val≤42)
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 4 p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 4 p):False :=by
  obtain ⟨b,Y,by'⟩:=affine_bit_basis H.lambda0
  obtain ⟨X,dx⟩:=dual_change Y
  let A:Layout≃ₗ[F] Layout := (X.prodCongr Y).prodCongr (LinearEquiv.refl F Plane)
  let E:Word 6≃ₗ[F] Word 6:=(wittBits.trans A).trans H.E
  have q (x:Word 6):D.qBase (E x)=q5 x:=by
    let p:=wittBits x
    change D.qBase (H.E ((X p.1.1,Y p.1.2),p.2))=_
    rw [H.form]
    have anis_eq:∀ a b:Plane,(a=0↔b=0)→anis a=anis b:=by decide
    rw [anis_eq _ _ X.map_eq_zero_iff,anis_eq _ _ Y.map_eq_zero_iff]
    rfl
  have marks (x:Word 6):D.planeMarkMass (E x)=if x∈marks5 b then 1 else 0 :=by
    by_cases n:x=0
    · rw [n,map_zero,D.no_origin_mark hr hf]
      simp [marks5]
    let p:=wittBits x
    let z:F:=if b then p.1.2 0 else 0
    have wtE:wt (T.eval (E x))=
        (if p.1.1=0 then 4*(z+p.2 1).val else 2)+(if p.1.2=0 then 0 else 2):=by
      change wt (T.eval (H.E ((X p.1.1,Y p.1.2),p.2)))=_
      rw [H.evalWeight,by',if_congr X.map_eq_zero_iff rfl rfl,if_congr Y.map_eq_zero_iff rfl rfl]
    have mem:E x∈L↔p.2=0:=H.inL _ _
    have q0 (e:p.2=0):
        Q ⟨E x,mem.mpr e⟩=dot p.1.1 p.1.2+z:=by
      have eq:E x=(H.J (X p.1.1,Y p.1.2)).val:=by
        change H.E ((X p.1.1,Y p.1.2),p.2)=_
        rw [e,H.atL]
      change Q ⟨E x,mem.mpr e⟩=_
      rw [show (⟨E x,mem.mpr e⟩:L)=H.J (X p.1.1,Y p.1.2) from Subtype.ext eq,
        H.auxForm,dx,by']
    have s:E x=D.markSum↔p=((0,0),unit 2 0):=by
      rw [←H.sAt]
      have a0:A ((0,0),unit 2 0)=(0,unit 2 0):=by
        change ((X 0,Y 0),unit 2 0)=(0,unit 2 0)
        rw [map_zero X,map_zero Y]
        rfl
      rw [←a0]
      change H.E (A p)=H.E (A ((0,0),unit 2 0))↔_
      exact (H.E.injective.eq_iff).trans A.injective.eq_iff
    have e:=D.aux24_recover_marks T L Q 4 lawL lawO (E x)
      (E.map_ne_zero_iff.mpr n)
    rw [wtE,q,if_congr s rfl rfl,show eps 4= -1 by decide] at e
    have equal: 4*D.planeMarkMass (E x)=extra5 b x:=by
      unfold extra5
      change _=(↑((if p.1.1=0 then 4*(z+p.2 1).val else 2)+(if p.1.2=0 then 0 else 2)):ℤ)-
        2*(q5 x).val-(if p.2=0 then 4*(dot p.1.1 p.1.2+z).val else 2)+(if p=((0,0),unit 2 0) then 4 else 0)
      by_cases h:p.2=0
      · rw [dif_pos (mem.mpr h),q0 h] at e
        rw [if_pos h]
        by_cases h':p=((0,0),unit 2 0) <;> simp only [h',ite_true,ite_false] at e ⊢ <;> omega
      · rw [dif_neg (fun k=>h (mem.mp k))] at e
        rw [if_neg h]
        by_cases h':p=((0,0),unit 2 0) <;> simp only [h',ite_true,ite_false] at e ⊢ <;> omega
    have member:x∈marks5 b↔extra5 b x=4:=by simp [marks5,n]
    rw [if_congr member rfl rfl]
    rcases D.mark_mass_is_bit hi hr (E x) with r|r
    · rw [r,mul_zero] at equal
      rw [r,if_neg (fun e=>by omega)]
    · rw [r,mul_one] at equal
      rw [r,if_pos equal.symm]
  cases b
  · have f (x:Word 6):D.qBase (E x)=FamilyNine02.data.form x:=(q x).trans (fixed5_zero.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyNine02.data E (marks5 false) f marks fixed5_zero.2 hk ev br hr m
    exact FamilyNine02.no_model M hk hd ev hf hi br hr empty m cap (a ▸ f)
  · have f (x:Word 6):D.qBase (E x)=FamilyNine03.data.form x:=(q x).trans (fixed5_one.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyNine03.data E (marks5 true) f marks fixed5_one.2 hk ev br hr m
    exact FamilyNine03.no_model M hk hd ev hf hi br hr empty m cap (a ▸ f)

end Binary57.NineAux24
