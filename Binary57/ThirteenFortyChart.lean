import Binary57.OddLabelNormal
import Binary57.PlaneNormal
import Binary57.ThirteenFortyIncidences
import Binary57.FourQuadricRows
import Binary57.ThirteenFortyRows
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {C:BinaryCode 57}

def chartBit (m:Fin 5) (x:Word 6):F :=
  bForm x+(if fixedCheck m x then 0 else 1)

structure FortyChart (D:Chart C 6 2) where
  m:Fin 5
  E:Word 6≃ₗ[F] Word 6
  L:Submodule F (Word 6)
  T:ExcessEvaluation D 8
  perm:Equiv.Perm (Fin 8)
  Q:L→F
  dim:Module.finrank F L=4
  q0:Q 0=0
  deg:degreeLE 2 Q
  gauss:(∑ x:L,sign (Q x))=4
  checks:∀ x,E x∈L ↔ fixedCheck m x
  eval:∀ x,Binary57.Cost.permute perm (T.eval (E x))=blockEmbed x
  q:∀ x,D.qBase (E x)=chartBit m x
  exceptional:∃ j:Fin 8,∀ i:Fin 8,D.auxG 6 (T.point i)=if i=j then 1 else 0
  inL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=4-4*(Q p).val+
    2*((D.qBase p.val).val:ℤ)+4*D.planeMarkMass p.val
  outL:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.planeMarkMass p

theorem forty_coordinates (D:Chart C 6 2)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (s:D.markSum=0) (w:mass (D.auxG 6)=40) :
    Nonempty (FortyChart D) := by
  obtain ⟨T,L,Q,dim,dq,q0,g,inj,even,j,i,o,par⟩:=D.thirteen_forty_embedding hk hd ev hf hi br hr empty m s w
  obtain ⟨a,size,range⟩:=D.eight_blocks T hr inj even
  have three:wt a=3:=size.resolve_right (fun ha=>by
    obtain ⟨x,hx⟩:=D.eight_full_exists T a ha range
    have p (x:Word 6):halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1):=par x
    obtain ⟨out,q⟩:=D.full_eight_off ev hr T.eval even L p x hx
    have bad:=o x out
    rw [hx,show wt fullEight=8 by decide,q,ZMod.val_one,
      D.mark_singular hk ev br hi hr empty x q] at bad
    omega)
  obtain ⟨E,p,hE⟩:=standardize_eval T inj a three range
  let P:=L.comap E.toLinearMap
  have dimP:Module.finrank F P=4:=by
    let E':P≃ₗ[F] L:=
      {toFun:=fun x=>⟨E x.val,x.property⟩
       invFun:=fun x=>⟨E.symm x.val,by change E (E.symm x.val)∈L; rw [E.apply_symm_apply]; exact x.property⟩
       left_inv:=fun x=>Subtype.ext (E.symm_apply_apply x.val)
       right_inv:=fun x=>Subtype.ext (E.apply_symm_apply x.val)
       map_add':=fun x y=>Subtype.ext (E.map_add x.val y.val)
       map_smul':=fun t x=>Subtype.ext (E.map_smul t x.val) }
    exact E'.finrank_eq.trans dim
  obtain ⟨u,v,u0,v0,uv,_,check⟩:=plane_checks P dimP
  have q (x:Word 6):D.qBase (E x)=bForm x+changeForm u v x:=by
    have h:=par (E x)
    change halfBit (T.eval (E x))=D.qBase (E x)+(if E x∈L then 0 else 1) at h
    have pp:x∈P↔E x∈L:=Iff.rfl
    have t:halfBit (T.eval (E x))=bForm x:=by
      unfold bForm halfBit
      have hh:=permute_weight p (T.eval (E x))
      rw [hE] at hh
      unfold wt at hh
      rw [hh]
    by_cases k:x∈P
    · have kl:=pp.mp k
      have ch:=check x |>.mp k
      simp only [t,kl,ite_true,add_zero] at h
      simp only [changeForm,ch.1,ch.2,eq_self,and_self,ite_true,add_zero]
      exact h.symm
    · have kl: E x∉L:=fun hx=>k (pp.mpr hx)
      have ch:¬(bPair u x=0 ∧ bPair v x=0):=fun e=>k ((check x).mpr e)
      simp only [t,kl,ite_false] at h
      rw [changeForm,if_neg ch,h,add_assoc,show (1:F)+1=0 by decide,add_zero]
  have ort:=twist_checks D E ev hr u v u0 q
  have gauss0:=D.sign_plane hk ev (by omega : delta C≠128)
  have gP:(∑ x:Word 6,sign (bForm x+changeForm u v x))= -8:=by
    have h:=Equiv.sum_comp E.toEquiv (fun x=>sign (D.qBase x))
    change (∑ x:Word 6,sign (D.qBase (E x)))=_ at h
    simp only [q] at h
    omega
  obtain ⟨t,R,e,Re,_,Rcheck⟩:=odd_label_normalization u v u0 v0 uv ort (nonsingular_check u v ort gP)
  have z (x:Word 6):E (R x)∈L ↔ fixedCheck t x:=(check _).trans (Rcheck x).symm
  have coord (x:Word 6):Binary57.Cost.permute (e.symm.trans p) (T.eval (E (R x)))=blockEmbed x:=by
    funext i
    change T.eval (E (R x)) (p (e.symm i))=blockEmbed x i
    have u:=congrFun (hE (R x)) (e.symm i)
    change T.eval (E (R x)) (p (e.symm i))=blockEmbed (R x) (e.symm i) at u
    rw [u,Re]
    change blockEmbed x (e (e.symm i))=blockEmbed x i
    rw [e.apply_symm_apply]
  have form (x:Word 6):D.qBase (E (R x))=chartBit t x:=by
    rw [q,chartBit,changeForm]
    have hf:bForm (R x)=bForm x:=by
      unfold bForm halfBit
      have h:=permute_weight e (blockEmbed x)
      rw [←Re] at h
      unfold wt at h
      rw [h]
    rw [hf]
    simp only [Rcheck x]
  exact ⟨⟨t,R.trans E,L,T,e.symm.trans p,Q,dim,q0,dq,g,z,coord,form,j,i,o⟩⟩

end Binary57.EightOdd
