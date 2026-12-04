import Binary57.SixSingReference
import Binary57.ScalarFamilyGeometry

namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation EvenFourCycle
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

def blockIndex : Fin 2 ⊕ Fin 4 ≃ Fin 6:=finSumFinEquiv

def extend4 (p:Equiv.Perm (Fin 4)):Equiv.Perm (Fin 6):=
  blockIndex.symm.trans ((Equiv.sumCongr (Equiv.refl _) p).trans blockIndex)

private theorem extend_inl (p:Equiv.Perm (Fin 4)) (i:Fin 2):
    extend4 p (blockIndex (Sum.inl i))=blockIndex (Sum.inl i):=by
  unfold extend4
  rw [Equiv.trans_apply,blockIndex.symm_apply_apply]
  rfl

private theorem extend_inr (p:Equiv.Perm (Fin 4)) (i:Fin 4):
    extend4 p (blockIndex (Sum.inr i))=blockIndex (Sum.inr (p i)):=by
  unfold extend4
  rw [Equiv.trans_apply,blockIndex.symm_apply_apply]
  rfl

private theorem extend_same (p:Equiv.Perm (Fin 4)) :
    Binary57.Cost.permute (extend4 p) firstPair=firstPair :=by
  funext i
  obtain ⟨k,rfl⟩:=blockIndex.surjective i
  cases k with
  | inl i =>
    change firstPair (extend4 p (blockIndex (Sum.inl i)))=_
    rw [extend_inl]
  | inr j =>
    change firstPair (extend4 p (blockIndex (Sum.inr j)))=firstPair (blockIndex (Sum.inr j))
    rw [extend_inr]
    exact (by decide : ∀ a b:Fin 4,firstPair (blockIndex (Sum.inr a))=
      firstPair (blockIndex (Sum.inr b))) _ _

private theorem extend_lift (p:Equiv.Perm (Fin 4)) (x:Word 4):
    Binary57.Cost.permute (extend4 p) (evenFourEmbed x)=evenFourEmbed (rename4 p.symm x):=by
  funext i
  obtain ⟨k,rfl⟩:=blockIndex.surjective i
  cases k with
  | inl i =>
    change evenFourEmbed x (extend4 p (blockIndex (Sum.inl i)))=_
    rw [extend_inl]
    fin_cases i <;> rfl
  | inr i =>
    change evenFourEmbed x (extend4 p (blockIndex (Sum.inr i)))=
      evenFourEmbed (rename4 p.symm x) (blockIndex (Sum.inr i))
    rw [extend_inr]
    have eq (x:Word 4) (j:Fin 4):evenFourEmbed x (blockIndex (Sum.inr j))=x j:=by fin_cases j <;> rfl
    rw [eq,eq]
    rfl

private theorem extend_one (p:Equiv.Perm (Fin 4)):
    Binary57.Cost.permute (extend4 p) (1:Word 6)=1:=rfl

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixSingRankFive D T)

theorem choose_canonical (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (par:∀ x,2∣wt (T.eval x)) (big:Bool)
    (full:(1:Word 6)∈H.Fm)
    (fours:(H.Fm.filter (fun x=>4≤wt x)).card=if big then 4 else 2) :
    ∃ J:SixSingRankFive D T,J.Fm=frameCanonical big:=by
  have k:(H.Fm.filter (fun x=>4≤wt x)).card=2∨
      (H.Fm.filter (fun x=>4≤wt x)).card=4:=by cases big <;> simp only [ite_true,Bool.false_eq_true,ite_false] at fours <;> omega
  obtain ⟨e,he,⟨p,ps,pe⟩,bits⟩:=H.form_frame ev par full k
  let P:=Binary57.Cost.permute (extend4 p)
  obtain ⟨J,_,_,eq⟩:=H.change_reference hk ev br hr par (extend4 p) (extend_same p)
  refine ⟨J,eq.trans ?_⟩
  have back (t:Word 4):rename4 p.symm (rename4 p t)=t:=(rename4 p).symm_apply_apply t
  have read (x:Word 6) (hx:x∈H.Fm.erase 1):
      x=evenFourEmbed (projection4 x)+(if decide (x=e)!=big then (1:Word 6) else 0):=by
    have cut:=H.frame_cuts ev par x (Finset.mem_erase.mp hx).2
    have b := bits x hx
    have asBit : x 0 • (1:Word 6)=(if decide (x=e)!=big then (1:Word 6) else 0):=by
      cases big
      · have c:(H.Fm.filter (fun x=>4≤wt x)).card=2:=fours
        rw [c] at b
        by_cases r:x=e
        · rw [show x 0=1 from by simpa only [ite_true,r] using b,one_smul]
          rw [show decide (x=e)=true from decide_eq_true r]; rfl
        · rw [show x 0=0 from by simpa only [ite_true,r,ite_false] using b,zero_smul]
          rw [show decide (x=e)=false from decide_eq_false r]; rfl
      · have c:(H.Fm.filter (fun x=>4≤wt x)).card=4:=fours
        rw [c] at b
        by_cases r:x=e
        · rw [show x 0=0 from by simpa only [show ¬(4:ℕ)=2 by decide,ite_false,r,ite_true] using b,zero_smul]
          rw [show decide (x=e)=true from decide_eq_true r]; rfl
        · rw [show x 0=1 from by simpa only [show ¬(4:ℕ)=2 by decide,ite_false,r] using b,one_smul]
          rw [show decide (x=e)=false from decide_eq_false r]; rfl
    exact (quotient_law x cut).1.symm.trans (congrArg (evenFourEmbed (projection4 x)+·) asBit)
  have rep (x:Word 6) (hx:x∈H.Fm.erase 1):
      ∃ t∈crossing,rename4 p t=projection4 x ∧ (x=e↔t=edge4 0 2):=by
    have m:projection4 x∈crossing.image (rename4 p):=ps.symm ▸ Finset.mem_image.mpr ⟨x,hx,rfl⟩
    obtain ⟨t,ht,hp⟩:=Finset.mem_image.mp m
    refine ⟨t,ht,hp,?_⟩
    constructor
    · intro r
      rw [r,←pe] at hp
      exact (rename4 p).injective hp
    · intro r
      subst t
      have h:projection4 x=projection4 e:=hp.symm.trans pe
      have nz:= (Finset.mem_erase.mp hx).1
      have ne:= (Finset.mem_erase.mp he).1
      have m1:=H.frame_cuts ev par x (Finset.mem_erase.mp hx).2
      have m2:=H.frame_cuts ev par e (Finset.mem_erase.mp he).2
      have d:(x=e∨x+e=1):=
        (by decide +kernel : ∀ x e:Word 6,x∈evenCuts → e∈evenCuts →
          projection4 x=projection4 e → x=e∨x+e=1) _ _ m1 m2 h
      by_contra n
      exact H.frame_avoids x (Finset.mem_erase.mp hx).2 e (Finset.mem_erase.mp he).2 n
        ((d.resolve_left n).symm ▸ full)
  have pos (x:Word 6) (hx:x∈H.Fm.erase 1) (t:Word 4)
      (pr:rename4 p t=projection4 x) (e':x=e↔t=edge4 0 2):
      P x=evenFourEmbed t+(if decide (t=edge4 0 2)!=big then (1:Word 6) else 0):=by
    have h:=read x hx
    conv_lhs => rw [h]
    rw [map_add,extend_lift,←pr,back]
    by_cases ht:t=edge4 0 2
    · have hx':x=e:=e'.mpr ht
      simp only [ht,hx',decide_true]
      split <;> first | exact rfl | rw [extend_one] | rw [map_zero]
    · have hx':x≠e:=mt e'.mp ht
      simp only [ht,hx',decide_false]
      split <;> first | exact rfl | rw [extend_one] | rw [map_zero]
  ext y
  constructor
  · intro mem
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp mem
    by_cases p:x=1
    · subst x; rw [extend_one]; exact Finset.mem_insert_self _ _
    · have x0:x∈H.Fm.erase 1:=Finset.mem_erase.mpr ⟨p,hx⟩
      obtain ⟨v,hv,e,b⟩:=rep x x0
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,hv,(pos x x0 v e b).symm⟩)
  · intro mem
    rcases Finset.mem_insert.mp mem with rfl|mem
    · exact Finset.mem_image.mpr ⟨1,full,extend_one _⟩
    · obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp mem
      have m:rename4 p t∈(H.Fm.erase 1).image projection4:=ps ▸ Finset.mem_image.mpr ⟨t,ht,rfl⟩
      obtain ⟨x,hx,e⟩:=Finset.mem_image.mp m
      obtain ⟨u,_,d,rel⟩:=rep x hx
      have r:t=u:=(rename4 p).injective (e.symm.trans d.symm)
      exact Finset.mem_image.mpr ⟨x,(Finset.mem_erase.mp hx).2,pos x hx t e.symm (r.symm ▸ rel)⟩

end Binary57.Chart.SixSingRankFive
