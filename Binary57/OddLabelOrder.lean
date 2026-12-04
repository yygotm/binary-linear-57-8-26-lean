import Binary57.TwoBitLabels
import Binary57.ResidualMatch
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def relabel (p:Fin 6) (i:Fin 4):Fin 4 :=
  if p=0 then i
  else if p=1 then #[0,2,1,3][i]
  else if p=2 then #[0,3,2,1][i]
  else if p=3 then #[0,1,3,2][i]
  else if p=4 then #[0,3,1,2][i]
  else #[0,2,3,1][i]

noncomputable def labelOrder (p:Fin 6):Fin 4≃Fin 4 :=
  Equiv.ofBijective (relabel p) ⟨(by decide : ∀ p:Fin 6,Function.Injective (relabel p)) p,
    Finite.surjective_of_injective ((by decide : ∀ p:Fin 6,Function.Injective (relabel p)) p)⟩

def fixedLabels (i:Fin 5) (j:Fin 8):Fin 4 :=
  if i=0 then #[0,0,0,0,1,1,2,2][j]
  else if i=1 then #[0,1,1,0,0,0,2,2][j]
  else if i=2 then #[0,1,1,0,1,1,2,2][j]
  else if i=3 then #[1,2,3,1,1,1,2,3][j]
  else #[0,1,1,0,2,2,2,2][j]

theorem switch_counts {I:Type*} (S:Finset I) (f:I→Fin 4) (p:Fin 6) :
    imageCounts S (fun j=>relabel p (f j))=(imageCounts S f).switch p := by
  let n:=imageCounts S f
  have lab (r:Fin 4):∀ j,relabel p (f j)=r ↔ f j=(labelOrder p).symm r :=
    fun j=>(Equiv.apply_eq_iff_eq_symm_apply (labelOrder p)).symm.symm
  have e (r:Fin 4):S.filter (fun i=>relabel p (f i)=r)=S.filter (fun i=>f i=(labelOrder p).symm r):=
    Finset.filter_congr (fun i _=>lab r i)
  have symm (r i:Fin 4) (t:relabel p i=r):(labelOrder p).symm r=i:=
    (labelOrder p).symm_apply_eq.mpr t.symm
  unfold imageCounts LabelCounts.switch
  rw [e,e,e]
  fin_cases p
  · rw [symm 1 1 (by decide),symm 2 2 (by decide),symm 3 3 (by decide)]
    rfl
  · rw [symm 1 2 (by decide),symm 2 1 (by decide),symm 3 3 (by decide)]
    rfl
  · rw [symm 1 3 (by decide),symm 2 2 (by decide),symm 3 1 (by decide)]
    rfl
  · rw [symm 1 1 (by decide),symm 2 3 (by decide),symm 3 2 (by decide)]
    rfl
  · rw [symm 1 2 (by decide),symm 2 3 (by decide),symm 3 1 (by decide)]
    rfl
  · rw [symm 1 3 (by decide),symm 2 1 (by decide),symm 3 2 (by decide)]
    rfl

theorem all_label_counts {I:Type*} (S:Finset I) (f:I→Fin 4):
    (S.filter (fun i=>f i=0)).card+(imageCounts S f).total=S.card := by
  unfold imageCounts LabelCounts.total
  simp only [Finset.card_filter]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun i _=>(by decide : ∀ j:Fin 4,
    (if j=0 then 1 else 0)+((if j=1 then 1 else 0)+(if j=2 then 1 else 0)+(if j=3 then 1 else 0))=1) (f i))]
  simp

 
theorem choose_odd_labels (u v:Word 6) (u0:u≠0) (v0:v≠0) (uv:u≠v)
    (ort:bPair u v=0) (nz:bForm u=1 ∨ bForm v=1) :
    ∃ (m:Fin 5) (p:Fin 6) (e:Fin 8≃Fin 8),∀ j,
      (j.val<3 ↔ (e j).val<3) ∧
      fixedLabels m (e j)=relabel p (labelBit (blockEmbed u j) (blockEmbed v j)) := by
  obtain ⟨p,h⟩:=odd_label_pattern u v u0 v0 uv ort nz
  let I:=Finset.univ.filter (fun i:Fin 8=>i.val<3)
  let J:=Finset.univ.filter (fun i:Fin 8=>¬i.val<3)
  let f (i:Fin 8):=relabel p (labelBit (blockEmbed u i) (blockEmbed v i))
  change ((imageCounts I _).switch p,(imageCounts J _).switch p)∈oddPatterns at h
  have eI:=switch_counts I (fun j=>labelBit (blockEmbed u j) (blockEmbed v j)) p
  have eJ:=switch_counts J (fun j=>labelBit (blockEmbed u j) (blockEmbed v j)) p
  change imageCounts I f=_ at eI
  change imageCounts J f=_ at eJ
  rw [←eI,←eJ] at h
  have enum:List.ofFn (fun m:Fin 5=>(imageCounts I (fixedLabels m),imageCounts J (fixedLabels m)))=oddPatterns:=by decide
  rw [←enum] at h
  obtain ⟨m,hm⟩:=List.mem_ofFn.mp h
  have one: imageCounts I (fixedLabels m)=imageCounts I f:=congrArg Prod.fst hm
  have two: imageCounts J (fixedLabels m)=imageCounts J f:=congrArg Prod.snd hm
  have block_counts (S:Finset (Fin 8)) (e:imageCounts S (fixedLabels m)=imageCounts S f) (r:Fin 4):
      (S.filter (fun j=>f j=r)).card=(S.filter (fun j=>fixedLabels m j=r)).card:=by
    fin_cases r
    · have h:=all_label_counts S f
      have h':=all_label_counts S (fixedLabels m)
      rw [e] at h'
      change (S.filter (fun j=>f j=0)).card=(S.filter (fun j=>fixedLabels m j=0)).card
      omega
    · exact congrArg LabelCounts.a e.symm
    · exact congrArg LabelCounts.b e.symm
    · exact congrArg LabelCounts.c e.symm
  obtain ⟨e,law⟩:=Cost.match_labels (K:=Bool×Fin 4)
    (fun j:Fin 8=>(decide (j.val<3),f j)) (fun j:Fin 8=>(decide (j.val<3),fixedLabels m j)) (by
      intro ⟨b,r⟩
      cases b
      · have q (g:Fin 8→Fin 4):Finset.univ.filter (fun j:Fin 8=>(decide (j.val<3),g j)=(false,r))=
            J.filter (fun j=>g j=r):=by ext j; simp [J,Prod.mk.injEq,decide_eq_false_iff_not]
        rw [q,q]
        exact block_counts J two r
      · have q (g:Fin 8→Fin 4):Finset.univ.filter (fun j:Fin 8=>(decide (j.val<3),g j)=(true,r))=
            I.filter (fun j=>g j=r):=by ext j; simp [I,Prod.mk.injEq,decide_eq_true_eq]
        rw [q,q]
        exact block_counts I one r)
  refine ⟨m,p,e,fun j=>⟨?_,congrArg Prod.snd (law j)⟩⟩
  have eq:=congrArg Prod.fst (law j)
  simp only [decide_eq_decide] at eq
  exact eq.symm

end Binary57.EightOdd
