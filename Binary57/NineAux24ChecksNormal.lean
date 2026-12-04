import Binary57.NineAux24CheckSizes
import Binary57.ResidualMatch
namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic ExcessEvaluation
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

def first7 : Word 7:=fun (i:Fin 7)=>if i.val<2 then 1 else 0
def second7 : Word 7 := ![0,0,1,1,0,0,0]

def start7 (wide:Bool):Word 7:=if wide then (fun i=>if i.val<4 then 1 else 0) else first7
def end7 (wide:Bool):Word 7:=if wide then ![0,0,0,0,1,1,0] else second7

def pattern7 (wide:Bool) (y:Word 7):Prop:=dot (start7 wide) y=0∧dot (end7 wide) y=0
instance (wide:Bool) (y:Word 7):Decidable (pattern7 wide y):=by unfold pattern7; infer_instance

theorem disjoint_permutation (u v:Word 7) (wide:Bool) (dis:∀ i,u i*v i=0)
    (wu:wt u=wt (start7 wide)) (wv:wt v=wt (end7 wide)):
    ∃ e:Equiv.Perm (Fin 7),Binary57.Cost.permute e u=start7 wide ∧ Binary57.Cost.permute e v=end7 wide :=by
  let a:=start7 wide
  let b:=end7 wide
  let L (x y:Word 7) (i:Fin 7):Fin 3:=if x i=1 then 1 else if y i=1 then 2 else 0
  have card1 (x y:Word 7):(Finset.univ.filter (fun i=>L x y i=1)).card=wt x:=by
    have e : ∀ i:Fin 7,L x y i=1↔x i≠0:=by
      intro i
      exact (by decide : ∀ a b:F,((if a=1 then 1 else if b=1 then 2 else 0):Fin 3)=1↔a≠0) _ _
    simp only [e,wt]
    rfl
  have card2 (x y:Word 7) (z:∀ i,x i*y i=0):(Finset.univ.filter (fun i=>L x y i=2)).card=wt y:=by
    have e : ∀ i:Fin 7,L x y i=2↔y i≠0:=by
      intro i
      exact (by decide : ∀ a b:F,a*b=0→(((if a=1 then 1 else if b=1 then 2 else 0):Fin 3)=2↔b≠0)) _ _ (z i)
    simp only [e,wt]
    rfl
  have tot (x y:Word 7):
      (Finset.univ.filter (fun i=>L x y i=0)).card+(Finset.univ.filter (fun i=>L x y i=1)).card+
        (Finset.univ.filter (fun i=>L x y i=2)).card=7:=by
    have e:=Finset.card_eq_sum_card_fiberwise (s:=(Finset.univ:Finset (Fin 7)))
      (t:=(Finset.univ:Finset (Fin 3))) (f:=L x y) (fun _ _=>Finset.mem_univ _)
    rw [Fin.sum_univ_three] at e
    exact e.symm.trans (by decide)
  have a0:∀ i,a i*b i=0:=(by decide : ∀ w:Bool,∀ i:Fin 7,start7 w i*end7 w i=0) wide
  have h1:(Finset.univ.filter (fun i=>L a b i=1)).card=(Finset.univ.filter (fun i=>L u v i=1)).card:=by
    rw [card1,card1,wu]
  have h2:(Finset.univ.filter (fun i=>L a b i=2)).card=(Finset.univ.filter (fun i=>L u v i=2)).card:=by
    rw [card2 _ _ a0,card2 _ _ dis,wv]
  have h0:(Finset.univ.filter (fun i=>L a b i=0)).card=(Finset.univ.filter (fun i=>L u v i=0)).card:=by
    have t:=tot a b
    have u:=tot u v
    omega
  obtain ⟨e,law⟩:=Cost.match_labels (L a b) (L u v) (fun i=>by fin_cases i <;> assumption)
  refine ⟨e,funext (fun i=>?_ ),funext (fun i=>?_ )⟩
  · change u (e i)=a i
    have t:=law i
    exact (by decide : ∀ a b c d:F,a*b=0→c*d=0→
      ((if c=1 then 1 else if d=1 then 2 else 0):Fin 3)=(if a=1 then 1 else if b=1 then 2 else 0)→c=a)
      _ _ _ _ (a0 i) (dis (e i)) t
  · change v (e i)=b i
    have t:=law i
    exact (by decide : ∀ a b c d:F,a*b=0→c*d=0→
      ((if c=1 then 1 else if d=1 then 2 else 0):Fin 3)=(if a=1 then 1 else if b=1 then 2 else 0)→d=b)
      _ _ _ _ (a0 i) (dis (e i)) t

private theorem seven_transport (e:Equiv.Perm (Fin 7)):
    ∃ M:Word 6≃ₗ[F] Word 6,Binary57.Cost.permute e ∘ evenSeven ∘ M=evenSeven :=by
  let P:=Binary57.Cost.permute e
  let A:=P.toLinearMap.comp evenSeven
  have ai:Function.Injective A:=P.injective.comp evenSeven_inj
  have eq:A.range=evenSeven.range:=by
    ext y
    rw [evenSeven_range,LinearMap.mem_ker]
    change y∈A.range↔dot y (1:Word 7)=0
    obtain ⟨x,rfl⟩:=P.surjective y
    have h:dot (P x) 1=dot x 1:=by
      have p:=coordinate_permute_dot e x (1:Word 7)
      have z:P (1:Word 7)=1:=rfl
      rwa [z] at p
    rw [h,←show x∈evenSeven.range↔dot x 1=0 by rw [evenSeven_range,LinearMap.mem_ker]; rfl]
    constructor
    · rintro ⟨w,h⟩
      exact ⟨w,P.injective h⟩
    · rintro ⟨w,rfl⟩
      exact ⟨w,rfl⟩
  let J:=LinearEquiv.ofInjective A ai
  let M:Word 6≃ₗ[F] Word 6:=(LinearEquiv.ofInjective evenSeven evenSeven_inj).trans
    ((LinearEquiv.ofEq _ _ eq.symm).trans J.symm)
  refine ⟨M,funext (fun x=>?_)⟩
  change (J (J.symm ((LinearEquiv.ofEq _ _ eq.symm) ((LinearEquiv.ofInjective evenSeven evenSeven_inj) x)))).val=_
  rw [J.apply_symm_apply]
  rfl

theorem seven_transport_public (e:Equiv.Perm (Fin 7)):
    ∃ M:Word 6≃ₗ[F] Word 6,Binary57.Cost.permute e ∘ evenSeven ∘ M=evenSeven :=
  seven_transport e

structure CheckModel {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 7)
    (L:Submodule F (Word 6)) where
  wide:Bool
  E:Word 6≃ₗ[F] Word 6
  perm:Equiv.Perm (Fin 7)
  eval:∀ x,Binary57.Cost.permute perm (T.eval (E x))=evenSeven x
  inside:∀ x,E x∈L↔pattern7 wide (evenSeven x)
  form:∀ x,D.qBase (E x)=paritySeven x+(if pattern7 wide (evenSeven x) then 0 else 1)

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 7}
  (H:FullSeven T)

include H in
theorem normalized_checks (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2)
    (L:Submodule F (Word 6)) (dim:Module.finrank F L=4)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1)):
    Nonempty (CheckModel T L):=by
  let L0:=L.comap H.E.toLinearMap
  have ld:Module.finrank F L0=4:=by
    have eq:((L0.map H.E.toLinearMap):Submodule F (Word 6))=L:=by
      rw [Submodule.map_comap_eq,LinearEquiv.range,top_inf_eq]
    exact ((Submodule.equivMapOfInjective H.E.toLinearMap H.E.injective L0).finrank_eq).trans (eq.symm ▸ dim)
  obtain ⟨u,v,un,vn,uv,e⟩:=checks_for_four L0 ld
  have q (x:Word 6):D.qBase (H.E x)=paritySeven x+twist u v x:=by
    have z:=par (H.E x)
    rw [H.commutes,show halfBit (evenSeven x)=paritySeven x from rfl] at z
    change paritySeven x=D.qBase (H.E x)+(if x∈L0 then 0 else 1) at z
    rw [if_congr (e x) rfl rfl] at z
    exact (by decide : ∀ a b c:F,a=b+c→b=a+c) _ _ _ z
  have o:=isotropic_check H.E ev hr u v un q
  have g0:=D.sign_plane hk ev (by omega : delta C≠128)
  rw [br,←Equiv.sum_comp H.E.toEquiv (fun x=>sign (D.qBase x))] at g0
  change 4*(∑ x:Word 6,sign (D.qBase (H.E x)))=2*(112:ℤ)-256 at g0
  simp only [q] at g0
  obtain ⟨a,b,na,nb,dis,wa,wb,ab⟩:=disjoint_checks u v un vn uv o (by omega)
  let k:=decide (wt (evenSeven b)=4)
  have permuted : ∃ p:Equiv.Perm (Fin 7),
      ∀ x,(ep u x=0 ∧ ep v x=0)↔pattern7 k (Binary57.Cost.permute p (evenSeven x)) :=by
    rcases wb with w|w
    · have v:k=false:=by change decide (wt (evenSeven b)=4)=false; rw [w]; decide
      obtain ⟨p,p0,p1⟩:=disjoint_permutation _ _ false dis (wa.trans (by decide)) (w.trans (by decide))
      refine ⟨p,fun x=>?_⟩
      rw [ab,v,pattern7,←p0,←p1,coordinate_permute_dot,coordinate_permute_dot]
      rfl
    · have v:k=true:=by change decide (wt (evenSeven b)=4)=true; rw [w]; decide
      obtain ⟨p,p0,p1⟩:=disjoint_permutation _ _ true (fun i=>by rw [mul_comm,dis])
        (w.trans (by decide)) (wa.trans (by decide))
      refine ⟨p,fun x=>?_⟩
      rw [ab,v,pattern7,←p0,←p1,coordinate_permute_dot,coordinate_permute_dot]
      exact and_comm
  obtain ⟨p,r⟩:=permuted
  obtain ⟨M,Mp⟩:=seven_transport p
  have mp (x:Word 6):Binary57.Cost.permute p (evenSeven (M x))=evenSeven x:=congrFun Mp x
  let E:=M.trans H.E
  have s (x:Word 6):E x∈L↔pattern7 k (evenSeven x):=by
    change M x∈L0↔_
    rw [e,r,mp]
  refine ⟨⟨k,E,p,fun x=>?_,s,fun x=>?_⟩⟩
  · change Binary57.Cost.permute p (T.eval (H.E (M x)))=_
    rw [H.commutes,mp]
  · have h:=par (E x)
    change halfBit (T.eval (H.E (M x)))=D.qBase (E x)+_ at h
    have w:wt (T.eval (H.E (M x)))=wt (evenSeven x):=by
      rw [H.commutes,←coordinate_permute_wt p,mp]
    have z:halfBit (T.eval (H.E (M x)))=paritySeven x:=congrArg (fun c:ℕ=>((c/2:ℕ):F)) w
    rw [z,if_congr (s x) rfl rfl] at h
    exact (by decide : ∀ a b c:F,a=b+c→b=a+c) _ _ _ h

end Binary57.NineAux24
