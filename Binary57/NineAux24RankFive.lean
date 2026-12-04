import Binary57.NineAux24BlockMap
import Binary57.Aux24Pairing
namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open EightEven
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

structure RankFiveChart {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 7)
    (L:Submodule F (Word 6)) (Q:L→F) where
  E:Layout≃ₗ[F] Word 6
  J:XY≃ₗ[F] L
  lambda0:Plane→ₗ[F] F
  atL:∀ x,E (x,0)=(J x).val
  inL:∀ x r,E (x,r)∈L↔r=0
  sAt:E (0,unit 2 0)=D.markSum
  form:∀ x y r,D.qBase (E ((x,y),r))=anis x+anis y+anis r
  evalWeight:∀ x y r,wt (T.eval (E ((x,y),r)))=
    (if x=0 then 4*(lambda0 y+r 1).val else 2)+(if y=0 then 0 else 2)
  auxForm:∀ x y,Q (J (x,y))=dot x y+lambda0 y

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 7} (S:Sites T)

include S in
theorem rank_five_chart (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (L:Submodule F (Word 6)) (dim:Module.finrank F L=4) (Q:L→F)
    (qdeg:degreeLE 2 Q) (qz:Q 0=0) (gauss:(∑ x:L,sign (Q x))=4)
    (ns:D.markSum≠0) (even:∀ x,2∣wt (T.eval x))
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (isol:∀ p,T.eval p=0→p=0∨p=D.markSum∧p∉L)
    (ker:Module.finrank F T.eval.ker=1)
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 4 p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 4 p):
    Nonempty (RankFiveChart D T L Q) :=by
  let K:=evaluationRadical T.eval
  have sk:T.eval D.markSum=0:=by
    have t: Nontrivial T.eval.ker:=Module.nontrivial_of_finrank_pos (by rw [ker]; decide)
    obtain ⟨x,x0⟩:=exists_ne (0:T.eval.ker)
    have px:=LinearMap.mem_ker.mp x.property
    rcases isol x.val px with h|h
    · exact (x0 (Subtype.ext h)).elim
    · rwa [h.1] at px
  have kS:D.markSum∈K:=(mem_evaluationRadical _ _).mpr (fun x=>by rw [sk]; simp [dot])
  have pkS:S.P D.markSum=0:=embed_inj (by
    rw [←S.eval,sk,map_zero,map_zero])
  obtain ⟨a,atA⟩:=S.sur (0,1)
  have ak:a∈K:=by
    change a∈evaluationRadical T.eval
    rw [S.radical_eq,LinearMap.mem_ker]
    exact congrArg Prod.fst atA
  let s:K:=⟨D.markSum,kS⟩
  let r:K:=⟨a,ak⟩
  have sn:s≠0:=fun e=>ns (congrArg Subtype.val e)
  have rn:r≠0:=fun e=>by
    have z:a=0:=congrArg Subtype.val e
    rw [z,map_zero] at atA
    exact (by decide : (0:Target)≠(0,1)) atA
  have sr:s≠r:=fun e=>by
    have z:=congrArg (fun x:K=>S.P x.val) e
    change S.P D.markSum=S.P a at z
    rw [pkS,atA] at z
    exact (by decide : (0:Target)≠(0,1)) z
  let V:=pairSpan s r
  have inj:Function.Injective V:=pairSpan_injective s r sn rn sr
  have rc:Fintype.card Plane=Fintype.card K:=by
    rw [Module.card_eq_pow_finrank (K:=F) (V:=K)]
    change Fintype.card Plane=Fintype.card F^Module.finrank F (evaluationRadical T.eval)
    rw [S.radical_dimension]
    decide
  let R:Plane≃ₗ[F] K:=LinearEquiv.ofBijective V
    ((Fintype.bijective_iff_injective_and_card V).mpr ⟨inj,rc⟩)
  have R0:R (unit 2 0)=s:=by change pairSpan s r (unit 2 0)=s; simp [pairSpan,unit]
  have Rimg (p:Plane):S.P (R p).val=(0,p 1):=by
    change S.P (p 0 • D.markSum+p 1 • a)=_
    rw [map_add,map_smul,map_smul,pkS,atA,smul_zero,zero_add,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
  obtain ⟨disj,_⟩:=D.aux24_pulled_radical ev hr T.eval even L par
  obtain ⟨J,j⟩:=perpendicular_section S.project S.radical_eq.symm L dim disj
  obtain ⟨E,fit,q⟩:=D.aux24_polar_split ev hr T.eval even L par dim S.radical_dimension S.radical_zero
  let B:Layout≃ₗ[F] Word 6:=(J.prodCongr R).trans E
  let lambda1:XY→ₗ[F] F:=(LinearMap.snd F XY F).comp (S.P.comp (L.subtype.comp J.toLinearMap))
  let lambda0:Plane→ₗ[F] F:=lambda1.comp (LinearMap.inr F Plane Plane)
  have expr (x:XY) (p:Plane):B (x,p)=(J x).val+(R p).val:=fit (J x) (R p)
  have bl (x:XY):B (x,0)=(J x).val:=by rw [expr,map_zero,Submodule.coe_zero,add_zero]
  have bz (x:XY) (p:Plane):B (x,p)∈L↔p=0:=by
    rw [expr]
    constructor
    · intro e
      have t:(R p).val∈L:=by
        have v:=L.sub_mem e (J x).property
        rw [add_comm,add_sub_cancel_right] at v
        exact v
      have v:(R p).val∈K⊓L:=⟨(R p).property,t⟩
      rw [disj.eq_bot,Submodule.mem_bot] at v
      exact R.map_eq_zero_iff.mp (Subtype.ext v)
    · rintro rfl
      rw [map_zero,Submodule.coe_zero,add_zero]
      exact (J x).property
  have qB (x y p:Plane):D.qBase (B ((x,y),p))=anis x+anis y+anis p:=by
    refine (q (J (x,y)) (R p)).trans ?_
    rw [S.parity,show (S.P (J (x,y)).val).1=(x,y) from j _,if_congr R.map_eq_zero_iff rfl rfl]
    congr 1
    exact (by decide : ∀ a:Plane,(if a=0 then 0 else 1)=anis a) p
  have wB (x y p:Plane):wt (T.eval (B ((x,y),p)))=
      (if x=0 then 4*(lambda0 y+p 1).val else 2)+(if y=0 then 0 else 2):=by
    have e:S.P (J (x,y)).val=((x,y),lambda1 (x,y)):=Prod.ext (j _) rfl
    rw [S.weight,expr,map_add,Rimg,e,show (((x,y),lambda1 (x,y)):Target)+(0,p 1)=
      ((x,y),lambda1 (x,y)+p 1) by simp,embed_weight]
    by_cases nz:x=0
    · subst x
      rfl
    · rw [if_neg nz,if_neg nz]
  have bsum:B (0,unit 2 0)=D.markSum:=by rw [expr,map_zero,Submodule.coe_zero,zero_add,R0]
  have q0z (x:XY) (n:x≠0): (J x).val≠0:=fun h=>n (J.map_eq_zero_iff.mp (Subtype.ext h))
  have noS (x:XY):(J x).val≠D.markSum:=by
    intro h
    rw [←bl,←bsum] at h
    exact (by decide : (0:Plane)≠unit 2 0) (congrArg Prod.snd (B.injective h))
  have bit1 (a:Plane) (an:a≠0):anis a=1:=(by decide : ∀ a:Plane,a≠0→anis a=1) a an
  have ax (x:XY) (n:x≠0) (q:D.qBase (J x).val=1) (z:F)
      (eq:wt (T.eval (J x).val)=2+4*z.val):Q (J x)=z:=by
    have a:=D.aux24_nonsingular_weight hk ev br hi hr empty T L Q 4 lawL lawO _ (q0z _ n) q
    rw [dif_pos (J x).property,if_neg (noS x),add_zero,eq,Nat.cast_add,Nat.cast_mul] at a
    change (2+4*(z.val:ℤ))=2+4*((Q (J x)).val:ℤ) at a
    apply ZMod.val_injective 2
    omega
  have left (x:Plane):Q (J (x,0))=(0:F):=by
    by_cases e:x=0
    · rw [e,show ((0:Plane),(0:Plane))=0 from rfl,map_zero,qz]
    · refine ax (x,0) (fun t=>e (congrArg Prod.fst t)) ?_ 0 ?_
      · rw [←bl,qB,bit1 x e]; decide
      · rw [←bl,wB,if_neg e]; decide
  have right (y:Plane):Q (J (0,y))=lambda0 y:=by
    by_cases e:y=0
    · rw [e,show ((0:Plane),(0:Plane))=0 from rfl,map_zero,qz,map_zero]
    · refine ax (0,y) (fun t=>e (congrArg Prod.snd t)) ?_ (lambda0 y) ?_
      · rw [←bl,qB,bit1 y e]; decide
      · rw [←bl,wB,if_neg e]
        change 4*(lambda0 y+0).val+2=2+4*(lambda0 y).val
        rw [add_zero,add_comm]
  let f (x:XY):F:=Q (J x)
  have gf:(∑ x:XY,sign (f x))=4:=(Equiv.sum_comp J.toEquiv _).trans gauss
  have df:degreeLE 2 f:=degree_precomp 2 J.toLinearMap.toAddMonoidHom Q qdeg
  have fz:f 0=0:=by unfold f; rw [map_zero,qz]
  obtain ⟨P,p⟩:=auxiliary_pairing f df fz (Or.inl gf) 0 lambda0 left right
  let J1:=((LinearEquiv.refl F Plane).prodCongr P.symm).trans J
  let B1:=(((LinearEquiv.refl F Plane).prodCongr P.symm).prodCongr (LinearEquiv.refl F Plane)).trans B
  refine ⟨⟨B1,J1,lambda0.comp P.symm.toLinearMap,fun x=>bl _,fun x r=>bz _ _,?_,fun x y r=>?_,fun x y r=>?_,fun x y=>?_⟩⟩
  · change B ((0,P.symm 0),unit 2 0)=_
    rw [map_zero]
    exact bsum
  · change D.qBase (B ((x,P.symm y),r))=_
    rw [qB]
    have a:anis (P.symm y)=anis y:=(by decide : ∀ a b:Plane,(a=0↔b=0)→anis a=anis b) _ _ P.symm.map_eq_zero_iff
    rw [a]
  · change wt (T.eval (B ((x,P.symm y),r)))=_
    rw [wB,if_congr P.symm.map_eq_zero_iff rfl rfl]
    rfl
  · change f (x,P.symm y)=dot x y+lambda0 (P.symm y)
    rw [p,P.apply_symm_apply,LinearMap.zero_apply,add_zero]

end Binary57.NineAux24
