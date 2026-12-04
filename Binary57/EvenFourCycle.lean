import Binary57.FiveFramePentagon
import Binary57.SixAuxBlockChart
namespace Binary57.EvenFourCycle
open Binary58 BinaryBasics CodeArithmetic Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def edge4 (i j:Fin 4):Word 4:=unit 4 i+unit 4 j
def allEdges : Finset (Word 4):=Finset.univ.filter (fun x=>wt x=2)
def crossing : Finset (Word 4):={edge4 0 2,edge4 0 3,edge4 1 2,edge4 1 3}
def rename4 (p:Equiv.Perm (Fin 4)):Word 4≃ₗ[F] Word 4:=Binary57.Cost.permute p.symm

theorem rename_edge4 (p:Equiv.Perm (Fin 4)) (a b:Fin 4):
    rename4 p (edge4 a b)=edge4 (p a) (p b):=by
  funext j
  change unit 4 a (p.symm j)+unit 4 b (p.symm j)=unit 4 (p a) j+unit 4 (p b) j
  simp [unit,Pi.single_apply,p.symm_apply_eq]

theorem weight2_pair (x:Word 4) (wx:wt x=2):
    ∃ a b:Fin 4,a≠b∧x=edge4 a b :=by
  let S:Finset (Fin 4):=Finset.univ.filter (fun j=>x j≠0)
  have sc:S.card=2:=wx
  obtain ⟨a,b,ab,h⟩:=Finset.card_eq_two.mp sc
  refine ⟨a,b,ab,funext (fun j=>?_)⟩
  have q: x j≠0↔j=a∨j=b:=by
    have e:j∈S↔x j≠0:=by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [←e,h,Finset.mem_insert,Finset.mem_singleton]
  by_cases e:j=a
  · have n:j≠b:=fun f=>ab (e.symm.trans f)
    have x1:x j=1:=(Binary60.Low.bitCases _).resolve_left (q.mpr (Or.inl e))
    subst j
    simp [edge4,unit,ab,x1]
  · by_cases f:j=b
    · have x1:x j=1:=(Binary60.Low.bitCases _).resolve_left (q.mpr (Or.inr f))
      subst j
      simp [edge4,unit,ab.symm,x1]
    · have x0:x j=0:=not_not.mp (fun z=>(q.mp z).elim e f)
      simp [edge4,unit,Pi.single_apply,e,f,x0]

theorem four_relabel (a b c d:Fin 4) (ab:a≠b) (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d) (cd:c≠d):
    ∃ p:Equiv.Perm (Fin 4),p 0=a∧p 1=b∧p 2=c∧p 3=d :=by
  let f:Fin 4→Fin 4:=![a,b,c,d]
  have i:Function.Injective f:=by
    intro m n e
    fin_cases m <;> fin_cases n
    all_goals first
      | rfl
      | simp [f] at e
        exact False.elim (by
          first
          | exact ab e
          | exact ab e.symm
          | exact ac e
          | exact ac e.symm
          | exact ad e
          | exact ad e.symm
          | exact bc e
          | exact bc e.symm
          | exact bd e
          | exact bd e.symm
          | exact cd e
          | exact cd e.symm)
  exact ⟨Equiv.ofBijective f ⟨i,Finite.surjective_of_injective i⟩,rfl,rfl,rfl,rfl⟩

theorem cycle_normal (S:Finset (Word 4)) (sc:S.card=4) (ss:∑ x∈S,x=0)
    (w:∀ x∈S,wt x=2) (e:Word 4) (he:e∈S):
    ∃ p:Equiv.Perm (Fin 4),crossing.image (rename4 p)=S ∧ rename4 p (edge4 0 2)=e :=by
  have incl:S⊆allEdges:=fun x hx=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,w x hx⟩
  let R:=allEdges\S
  have rc:R.card=2:=by rw [Finset.card_sdiff_of_subset incl,show allEdges.card=6 by decide,sc]
  obtain ⟨U,V,uv,Ruv⟩:=Finset.card_eq_two.mp rc
  have hu:U∈R:=Ruv.symm ▸ Finset.mem_insert_self _ _
  have hv:V∈R:=Ruv.symm ▸ (by simp : V∈({U,V}:Finset (Word 4)))
  have zero:U+V=1:=by
    have h:=Finset.sum_sdiff (f:=id) incl
    change (∑ x∈R,x)+(∑ x∈S,x)=∑ x∈allEdges,x at h
    rw [Ruv,Finset.sum_pair uv,ss,add_zero,show (∑ x∈allEdges,x)=(1:Word 4) by decide] at h
    exact h
  obtain ⟨a,c,ac,ei⟩:=weight2_pair e (w e he)
  have u2:wt U=2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  have v2:wt V=2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  have disj (i:Fin 4):U i=0↔V i=1:=by
    have r:U i+V i=1:=congrFun zero i
    exact (by decide : ∀ a b:F,a+b=1→(a=0↔b=1)) _ _ r
  have take (W:Word 4) (wtW:wt W=2) (i:Fin 4) (on:W i=1):
      ∃ j:Fin 4,i≠j ∧ W=edge4 i j:=by
    obtain ⟨j,k,ne,t⟩:=weight2_pair W wtW
    have a:i=j∨i=k:=by
      have no:¬(i≠j∧i≠k):=fun e=>by
        rw [t] at on
        have r:edge4 j k i=0:=by simp [edge4,unit,Pi.single_apply,e.1,e.2]
        rw [r] at on
        exact (zero_ne_one : (0:F)≠1) on
      tauto
    rcases a with rfl|rfl
    · exact ⟨k,ne,t⟩
    · exact ⟨j,ne.symm,t.trans (add_comm _ _)⟩
  have c_cross (W:Word 4) (nx:W∈R) (w0:W a=1) (w1:W c=1):
      False:=by
    have wtW:wt W=2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp nx).1).2
    obtain ⟨j,aj,r⟩:=take W wtW a w0
    have e:c=j:=by
      by_contra t
      rw [r] at w1
      have x:edge4 a j c=0:=by simp [edge4,unit,Pi.single_apply,ac.symm,t]
      rw [x] at w1
      exact (zero_ne_one : (0:F)≠1) w1
    exact (Finset.mem_sdiff.mp nx).2 ((r.trans ((congrArg (edge4 a) e).symm.trans ei.symm)).symm ▸ he)
  have normalize (U V:Word 4) (hu:U∈R) (hv:V∈R) (sum:U+V=1) (u0:U a=1):
      ∃ p:Equiv.Perm (Fin 4),crossing.image (rename4 p)=S ∧ rename4 p (edge4 0 2)=e:=by
    have uc:U c=0:=(Binary60.Low.bitCases _).resolve_right (fun h=>c_cross U hu u0 h)
    have vc:V c=1:=((by decide : ∀ x y:F,x+y=1→(x=0↔y=1)) _ _ (congrFun sum c)).mp uc
    have v0:V a=0:=((by decide : ∀ x y:F,x+y=1→(x=1↔y=0)) _ _ (congrFun sum a)).mp u0
    obtain ⟨b,ab,eqU⟩:=take U ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2) a u0
    obtain ⟨d,cd,eqV⟩:=take V ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2) c vc
    have obu:U b=1:=by rw [eqU]; simp [edge4,unit,Pi.single_apply,ab.symm]
    have odv:V d=1:=by rw [eqV]; simp [edge4,unit,Pi.single_apply,cd.symm]
    have ovb:V b=0:=((by decide : ∀ x y:F,x+y=1→(x=1↔y=0)) _ _ (congrFun sum b)).mp obu
    have ad:a≠d:=fun h=>(zero_ne_one : (0:F)≠1) (v0.symm.trans ((congrArg V h).trans odv))
    have bc:b≠c:=fun h=>(zero_ne_one : (0:F)≠1) (ovb.symm.trans ((congrArg V h).trans vc))
    have bd:b≠d:=fun h=>(zero_ne_one : (0:F)≠1) (ovb.symm.trans ((congrArg V h).trans odv))
    obtain ⟨p,pa,pb,pc,pd⟩:=four_relabel a b c d ab ac ad bc bd cd
    have wu:rename4 p (edge4 0 1)=U:=by rw [rename_edge4,pa,pb,←eqU]
    have wv:rename4 p (edge4 2 3)=V:=by rw [rename_edge4,pc,pd,←eqV]
    have cover:allEdges.image (rename4 p)=allEdges:=by
      apply Finset.eq_of_subset_of_card_le
      · intro v h
        obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Chart.ExcessEvaluation.coordinate_permute_wt p.symm x).trans
          (Finset.mem_filter.mp hx).2⟩
      · rw [Finset.card_image_of_injective _ (rename4 p).injective]
    have old:({U,V}:Finset (Word 4))=R:=by
      have r:{U,V}⊆R:=by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
      have ne:U≠V:=by
        intro e
        have z:U 0+V 0=1:=congrFun sum 0
        rw [e,CharTwo.add_self_eq_zero] at z
        exact (zero_ne_one : (0:F)≠1) z
      exact Finset.eq_of_subset_of_card_le r (by rw [rc,Finset.card_pair ne])
    have rm:allEdges\R=S:=by
      change allEdges\(allEdges\S)=S
      ext x
      have z:=incl (x:=x)
      simp only [Finset.mem_sdiff]
      tauto
    refine ⟨p,?_,by rw [rename_edge4,pa,pc,←ei]⟩
    have f:crossing=allEdges\{edge4 0 1,edge4 2 3}:=by decide
    rw [f,Finset.image_sdiff _ _ (rename4 p).injective,cover,Finset.image_insert,Finset.image_singleton,wu,wv,old,rm]
  rcases Binary60.Low.bitCases (U a) with t|t
  · exact normalize V U hv hu ((add_comm _ _).trans zero) ((disj a).mp t)
  · exact normalize U V hu hv zero t

end Binary57.EvenFourCycle
