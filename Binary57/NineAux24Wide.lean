import Binary57.NineAux24Narrow
import Binary57.EvenFourCycle

namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EvenFourCycle
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def effective7 : Word 7:=![1,1,1,1,1,1,0]
def fourEmbedding : Word 4→ₗ[F] Word 7 where
  toFun x:=![x 0,x 1,x 2,x 3,0,0,0]
  map_add' :=by decide +kernel
  map_smul' :=by decide +kernel
def wideFour := fourEmbedding 1
def widePair := end7 true
def markedWide : Word 7:=fourEmbedding (edge4 0 2)
def selectedWide : Finset (Word 7):=
  {effective7,markedWide,effective7+markedWide,wideFour,
   effective7+fourEmbedding (edge4 0 1),effective7+fourEmbedding (edge4 2 3)}

def firstPerm (e:Equiv.Perm (Fin 4)):Equiv.Perm (Fin 7):=
  index43.symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans index43)

private theorem first_perm_l (p:Equiv.Perm (Fin 4)) (i:Fin 4):
    firstPerm p (index43 (Sum.inl i))=index43 (Sum.inl (p i)):=by
  unfold firstPerm
  rw [Equiv.trans_apply,index43.symm_apply_apply]
  rfl

private theorem first_perm_r (p:Equiv.Perm (Fin 4)) (i:Fin 3):
    firstPerm p (index43 (Sum.inr i))=index43 (Sum.inr i):=by
  unfold firstPerm
  rw [Equiv.trans_apply,index43.symm_apply_apply]
  rfl

theorem first_perm_embed (e:Equiv.Perm (Fin 4)) (x:Word 4):
    Binary57.Cost.permute (firstPerm e) (fourEmbedding x)=fourEmbedding (rename4 e.symm x):=by
  funext i
  obtain ⟨k,rfl⟩:=index43.surjective i
  cases k with
  | inr j =>
    change fourEmbedding x (firstPerm e (index43 (Sum.inr j)))=_
    rw [first_perm_r]
    fin_cases j <;> rfl
  | inl i =>
    change fourEmbedding x (firstPerm e (index43 (Sum.inl i)))=
      fourEmbedding (rename4 e.symm x) (index43 (Sum.inl i))
    rw [first_perm_l]
    change fourEmbedding x (index43 (Sum.inl (e i)))=fourEmbedding (rename4 e.symm x) (index43 (Sum.inl i))
    have h (x:Word 4) (i:Fin 4):fourEmbedding x (index43 (Sum.inl i))=x i:=by fin_cases i <;> rfl
    rw [h,h]
    rfl

theorem first_perm_checks (p:Equiv.Perm (Fin 4)) (x:Word 7):
    sevenInside true (Binary57.Cost.permute (firstPerm p) x)↔sevenInside true x:=by
  apply seven_inside_permute
  · rw [show start7 true=fourEmbedding 1 by decide]
    rw [first_perm_embed]
    rfl
  · funext i
    obtain ⟨k,rfl⟩:=index43.surjective i
    cases k with
    | inr j =>
      change widePair (firstPerm p (index43 (Sum.inr j)))=_
      rw [first_perm_r]
      rfl
    | inl j =>
      change widePair (firstPerm p (index43 (Sum.inl j)))=_
      rw [first_perm_l]
      change widePair (index43 (Sum.inl (p j)))=widePair (index43 (Sum.inl j))
      exact (by decide : ∀ i j:Fin 4,widePair (index43 (Sum.inl i))=widePair (index43 (Sum.inl j))) _ _

theorem first_perm_effective (p:Equiv.Perm (Fin 4)):
    Binary57.Cost.permute (firstPerm p) effective7=effective7:=by
  funext i
  obtain ⟨j,rfl⟩:=index43.surjective i
  cases j with
  | inr j =>
    change effective7 (firstPerm p (index43 (Sum.inr j)))=_
    rw [first_perm_r]
  | inl j =>
    change effective7 (firstPerm p (index43 (Sum.inl j)))=_
    rw [first_perm_l]
    change effective7 (index43 (Sum.inl (p j)))=effective7 (index43 (Sum.inl j))
    exact (by decide : ∀ i j:Fin 4,effective7 (index43 (Sum.inl i))=effective7 (index43 (Sum.inl j))) _ _

private theorem weight4_wide (x:Word 7) (h:sevenInside true x) (w:wt x=4):
    x=wideFour ∨ ∃ y:Word 4,wt y=2 ∧ x=effective7+fourEmbedding y:=
  (by decide +kernel : ∀ x:Word 7,sevenInside true x→wt x=4→
    x=wideFour ∨ ∃ y:Word 4,wt y=2 ∧ x=effective7+fourEmbedding y) x h w

private theorem pair4_cross (x s:Word 4) (wx:wt x=2) (ws:wt s=2)
    (sx:s≠x) (sc:s≠x+1):
    ∃ p:Equiv.Perm (Fin 4),rename4 p.symm x=edge4 0 1 ∧ rename4 p.symm s=edge4 0 2:=by
  obtain ⟨i,j,ij,e⟩:=weight2_pair x wx
  obtain ⟨u,v,uv,f⟩:=weight2_pair s ws
  have cross: (u=i∨u=j)∨(v=i∨v=j):=by
    by_contra! n
    have a:edge4 u v=edge4 i j+1:=by
      funext k
      exact (by decide +kernel : ∀ i j u v k:Fin 4,i≠j→u≠v→u≠i→u≠j→v≠i→v≠j→
        edge4 u v k=(edge4 i j+1) k) i j u v k ij uv n.1.1 n.1.2 n.2.1 n.2.2
    exact sc (f.trans (a.trans (congrArg (·+1) e.symm)))
  have arrange (a b c:Fin 4) (ab:a≠b) (ac:a≠c) (bc:b≠c)
      (xe:x=edge4 a b) (se:s=edge4 a c) :
      ∃ p:Equiv.Perm (Fin 4),rename4 p.symm x=edge4 0 1 ∧ rename4 p.symm s=edge4 0 2:=by
    obtain ⟨d,da,db,dc⟩:∃ d:Fin 4,d≠a∧d≠b∧d≠c:=
      (by decide : ∀ a b c:Fin 4,∃ d:Fin 4,d≠a∧d≠b∧d≠c) a b c
    obtain ⟨p,p0,p1,p2,_⟩:=four_relabel a b c d ab ac da.symm bc db.symm dc.symm
    refine ⟨p,?_,?_⟩
    · have h:rename4 p (edge4 0 1)=x:=by rw [rename_edge4,p0,p1,←xe]
      exact (congrArg (rename4 p.symm) h).symm.trans ((rename4 p).symm_apply_apply _)
    · have h:rename4 p (edge4 0 2)=s:=by rw [rename_edge4,p0,p2,←se]
      exact (congrArg (rename4 p.symm) h).symm.trans ((rename4 p).symm_apply_apply _)
  have go (a b c:Fin 4) (ab:a≠b) (ac:a≠c) (xe:x=edge4 a b) (se:s=edge4 a c):
      ∃ p:Equiv.Perm (Fin 4),rename4 p.symm x=edge4 0 1 ∧ rename4 p.symm s=edge4 0 2:=by
    have bc:b≠c:=fun r=>sx (se.trans ((congrArg (edge4 a) r.symm).trans xe.symm))
    exact arrange a b c ab ac bc xe se
  rcases cross with (r|r)|(r|r)
  · subst u; exact go i j v ij uv e f
  · subst u; exact go j i v ij.symm uv (e.trans (add_comm _ _)) f
  · subst v; exact go i j u ij uv.symm e (f.trans (add_comm _ _))
  · subst v; exact go j i u ij.symm uv.symm (e.trans (add_comm _ _)) (f.trans (add_comm _ _))

theorem normal_wide (s t u a b c:Word 7)
    (ws:wt s=2) (w:t=effective7) (whole:t+s=u) (rest:a+b+c=0)
    (ha:sevenInside true a) (hb:sevenInside true b) (hc:sevenInside true c)
    (hs:sevenInside true s) (wa:wt a=4) (wb:wt b=4) (wc:wt c=4)
    (ab:a≠b) (ac:a≠c) (bc:b≠c) (ua:u≠a) (ub:u≠b) (uc:u≠c):
    ∃ p:Equiv.Perm (Fin 7), (∀ x,sevenInside true (Binary57.Cost.permute p x)↔sevenInside true x) ∧
      Binary57.Cost.permute p s=markedWide ∧
      ({s,t,u,a,b,c}:Finset (Word 7)).image (Binary57.Cost.permute p)=selectedWide:=by
  subst t
  have any:a=wideFour∨b=wideFour∨c=wideFour:=by
    by_contra! n
    obtain ⟨p,_,pa⟩:=(weight4_wide a ha wa).resolve_left n.1
    obtain ⟨q,_,pb⟩:=(weight4_wide b hb wb).resolve_left n.2.1
    obtain ⟨r,_,pc⟩:=(weight4_wide c hc wc).resolve_left n.2.2
    have e:=congrFun rest (4:Fin 7)
    rw [pa,pb,pc] at e
    change ((1:F)+0)+((1:F)+0)+((1:F)+0)=0 at e
    exact (by decide : ¬(((1:F)+0)+((1:F)+0)+((1:F)+0)=0)) e
  have ex (a b:Word 7) (ha:sevenInside true a) (wa:wt a=4)
      (ab:wideFour+a+b=0) (na:a≠wideFour) (ua:u≠a) (ub:u≠b) (uf:u≠wideFour):
      ∃ p:Equiv.Perm (Fin 7), (∀ x,sevenInside true (Binary57.Cost.permute p x)↔sevenInside true x) ∧
        Binary57.Cost.permute p s=markedWide ∧
        ({s,effective7,u,wideFour,a,b}:Finset (Word 7)).image (Binary57.Cost.permute p)=selectedWide:=by
    obtain ⟨x,wx,ax⟩:=(weight4_wide a ha wa).resolve_left na
    have bx:b=effective7+fourEmbedding (x+1):=by
      have e:=ab
      rw [ax,wideFour] at e
      rw [map_add]
      have c:(fourEmbedding 1+(effective7+fourEmbedding x))+b=0:=e
      have d : (fourEmbedding 1+(effective7+fourEmbedding x))=b:=(add_eq_zero_iff_eq _ _).mp c
      rw [←d]
      abel
    have no:s≠widePair:=by
      intro e
      exact uf (whole.symm.trans ((congrArg (effective7+·) e).trans
        (by decide : effective7+widePair=wideFour)))
    have st: s=widePair∨∃ y:Word 4,wt y=2∧s=fourEmbedding y:=
      (by decide +kernel : ∀ y:Word 7,sevenInside true y→wt y=2→
        y=widePair∨∃ v:Word 4,wt v=2∧y=fourEmbedding v) s hs ws
    obtain ⟨y,wy,sy⟩:=st.resolve_left no
    have yx:y≠x:=fun e=>by
      apply ua
      exact whole.symm.trans ((congrArg (effective7+·) (sy.trans (congrArg fourEmbedding e))).trans ax.symm)
    have yc:y≠x+1:=fun e=>by
      apply ub
      exact whole.symm.trans ((congrArg (effective7+·) (sy.trans (congrArg fourEmbedding e))).trans bx.symm)
    obtain ⟨p,p0,p1⟩:=pair4_cross x y wx wy yx yc
    let P:=Binary57.Cost.permute (firstPerm p)
    have pe:P effective7=effective7:=first_perm_effective p
    have ps:P s=markedWide:=by rw [sy,first_perm_embed,p1]; rfl
    have pu:P u=effective7+markedWide:=by rw [←whole,map_add,pe,ps]
    have pa:P a=effective7+fourEmbedding (edge4 0 1):=by rw [ax,map_add,pe,first_perm_embed,p0]
    have pb:P b=effective7+fourEmbedding (edge4 2 3):=by
      rw [bx,map_add,pe,first_perm_embed,map_add,p0,
        show rename4 p.symm (1:Word 4)=1 from rfl,show edge4 0 1+1=edge4 2 3 by decide]
    have pf:P wideFour=wideFour:=by unfold wideFour; rw [first_perm_embed]; rfl
    refine ⟨firstPerm p,first_perm_checks p,ps,?_⟩
    simp only [Finset.image_insert,Finset.image_singleton]
    change ({P s,P effective7,P u,P wideFour,P a,P b}:Finset (Word 7))=_
    rw [ps,pe,pu,pf,pa,pb]
    decide
  rcases any with rfl|rfl|rfl
  · exact ex b c hb wb rest ab.symm ub uc ua
  · rw [show ({s,effective7,u,a,wideFour,c}:Finset (Word 7))={s,effective7,u,wideFour,a,c} by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto]
    exact ex a c ha wa (by rw [add_comm wideFour a]; exact rest) ab ua uc ub
  · rw [show ({s,effective7,u,a,b,wideFour}:Finset (Word 7))={s,effective7,u,wideFour,a,b} by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto]
    exact ex a b ha wa (by rw [add_assoc,add_comm wideFour (a+b)]; exact rest) ac ua ub uc

end Binary57.NineAux24
