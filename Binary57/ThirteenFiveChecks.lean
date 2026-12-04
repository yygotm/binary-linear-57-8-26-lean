import Binary57.OddAuxChart

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

private theorem check_select (i j:Fin 4) (ne:i≠j):
      ∃ a' b' c':F,(a'≠0∨b'≠0) ∧
        ∀ p q:F,a'*p+b'*q+c'=1↔
           (⟨p.val+2*q.val,by have t:=p.val_lt; have u:=q.val_lt; omega⟩:Fin 4)=i ∨
           (⟨p.val+2*q.val,by have t:=p.val_lt; have u:=q.val_lt; omega⟩:Fin 4)=j:=
    (by decide +kernel : ∀ i j:Fin 4,i≠j→∃ a b c:F,(a≠0∨b≠0) ∧
      ∀ p q:F,a*p+b*q+c=1↔
      (⟨p.val+2*q.val,by have t:=p.val_lt; have u:=q.val_lt; omega⟩:Fin 4)=i ∨
      (⟨p.val+2*q.val,by have t:=p.val_lt; have u:=q.val_lt; omega⟩:Fin 4)=j) i j ne

variable {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 8)

private theorem functional_dot (f:Word 8→ₗ[F] F) (x:Word 8):
    dot (fun i=>f (unit 8 i)) x=f x:=by
  conv_rhs => rw [←decompose x]
  simp only [map_sum,map_smul,smul_eq_mul,dot,mul_comm]

theorem three_checks (hr:Module.finrank F (radical C)=2)
    (dim:Module.finrank F T.eval.range=5) (even:∀ x,2∣wt (T.eval x)):
    ∃ a b:Word 8, (∀ x:Word 8,x∈T.eval.range↔dot fullEight x=0∧dot a x=0∧dot b x=0) ∧
      (∀ i j:Fin 4,i≠j→3≤
        ((Finset.univ:Finset (Fin 8)).filter (fun k=>EightOdd.label a b k=i∨EightOdd.label a b k=j)).card) :=by
  let R:=T.eval.range
  let V:=Word 8 ⧸ R
  have dimV:Module.finrank F V=3:=by
    have t:=R.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun,show Module.finrank F R=5 from dim] at t
    change Module.finrank F V+5=8 at t
    omega
  let P:Word 8→ₗ[F] F:=Binary60.dotLin fullEight
  have ker:R≤P.ker:=by
    rintro y ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change dot (T.eval x) fullEight=0
    rw [dot_comm,eight_parity]
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even x)
  let S:V→ₗ[F] F:=R.liftQ P ker
  have nz:S≠0:=by
    intro h
    have e:=DFunLike.congr_fun h (R.mkQ (unit 8 0))
    change dot (unit 8 0) fullEight=0 at e
    exact (by decide : dot (unit 8 0) fullEight≠0) e
  let K:=S.ker
  have kdim:Module.finrank F K=2:=by
    have f:=S.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr nz),finrank_top,Module.finrank_self,dimV] at f
    change 1+Module.finrank F K=3 at f
    omega
  let E:K≃ₗ[F] F×F:=LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,kdim])
  obtain ⟨r,sr⟩:=LinearMap.surjective_iff_ne_zero.mpr nz 1
  let G:V→ₗ[F] K:=(LinearMap.id-(S.smulRight r)).codRestrict K (fun x=>by
    apply LinearMap.mem_ker.mpr
    change S (x-S x • r)=0
    rw [map_sub,map_smul,sr,smul_eq_mul,mul_one,sub_self])
  let A:Word 8→ₗ[F] F:=((LinearMap.fst F F F).comp E.toLinearMap).comp (G.comp R.mkQ)
  let B:Word 8→ₗ[F] F:=((LinearMap.snd F F F).comp E.toLinearMap).comp (G.comp R.mkQ)
  let a:Word 8:=fun i=>A (unit 8 i)
  let b:Word 8:=fun i=>B (unit 8 i)
  have side (x:Word 8):dot a x=A x:=functional_dot A x
  have side' (x:Word 8):dot b x=B x:=functional_dot B x
  have app (x:Word 8):A x=(E (G (R.mkQ x))).1 ∧ B x=(E (G (R.mkQ x))).2:=⟨rfl,rfl⟩
  have all (x:Word 8):x∈R↔dot fullEight x=0∧dot a x=0∧dot b x=0:=by
    rw [side,side',dot_comm fullEight]
    change x∈R↔S (R.mkQ x)=0 ∧ _
    constructor
    · intro m
      have t:R.mkQ x=0:=(Submodule.Quotient.mk_eq_zero R).mpr m
      rw [(app x).1,(app x).2,t,map_zero S,map_zero G,map_zero E]
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨p,q,s⟩
      have z:E (G (R.mkQ x))=0:=Prod.ext q s
      have zg:G (R.mkQ x)=0:=E.map_eq_zero_iff.mp z
      apply (Submodule.Quotient.mk_eq_zero R).mp
      have e:=congrArg Subtype.val zg
      change R.mkQ x-S (R.mkQ x) • r=0 at e
      rw [p,zero_smul,sub_zero] at e
      exact e
  have ba (x:Word 8) (h:x∈R):A x=0:=(side x).symm.trans ((all x).mp h).2.1
  have bb (x:Word 8) (h:x∈R):B x=0:=(side' x).symm.trans ((all x).mp h).2.2
  have bc (x:Word 8) (h:x∈R):P x=0:=ker h
  refine ⟨a,b,all,fun i j ne=>?_⟩
  obtain ⟨a',b',c',nc,f⟩:=check_select i j ne
  let w:Word 8:=fun k=>a'*a k+b'*b k+c'
  have cc (x:Word 8):dot w x=a'*A x+b'*B x+c'*P x:=by
    have r : w=a' • a+b' • b+c' • fullEight:=by funext k; change _=a'*a k+b'*b k+c'*1; rw [mul_one]
    rw [r,dot_add_left,dot_add_left]
    have d (r:F) (u v:Word 8):dot (r • u) v=r*dot u v:=by
      unfold dot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc])
    rw [d,d,d,side,side',dot_comm fullEight]
    rfl
  have wn:w≠0:=by
    intro zero
    have low (v: F×F) :
        ∃ y:Word 8,P y=0 ∧ A y=v.1 ∧ B y=v.2:=by
      let t:=E.symm v
      obtain ⟨y,yq⟩:=Submodule.mkQ_surjective R t.val
      have ys:S (R.mkQ y)=0:=yq.symm ▸ t.property
      have tg:G (R.mkQ y)=t:=by
        apply Subtype.ext
        change R.mkQ y-S (R.mkQ y) • r=t.val
        rw [ys,zero_smul,sub_zero,yq]
      have k: E (G (R.mkQ y))=v:=(congrArg E tg).trans (E.apply_symm_apply v)
      exact ⟨y,ys,(app y).1.trans (congrArg Prod.fst k),(app y).2.trans (congrArg Prod.snd k)⟩
    rcases nc with nc|nc
    · obtain ⟨y,y0,y1,y2⟩:=low (1,0)
      have d:=cc y
      change A y=1 at y1
      change B y=0 at y2
      rw [zero,show dot (0:Word 8) y=0 from by unfold dot; simp,y0,y1,y2,mul_one,mul_zero,mul_zero,add_zero,add_zero] at d
      exact nc d.symm
    · obtain ⟨y,y0,y1,y2⟩:=low (0,1)
      have d:=cc y
      change A y=0 at y1
      change B y=1 at y2
      rw [zero,show dot (0:Word 8) y=0 from by unfold dot; simp,y0,y1,y2,mul_zero,mul_one,mul_zero,zero_add,add_zero] at d
      exact nc d.symm
  have ort (x:Word 6):dot w (T.eval x)=0:=by
    rw [cc,ba _ ⟨x,rfl⟩,bb _ ⟨x,rfl⟩,bc _ ⟨x,rfl⟩]
    simp
  have eq:wt w=((Finset.univ:Finset (Fin 8)).filter (fun k=>EightOdd.label a b k=i∨EightOdd.label a b k=j)).card:=by
    unfold wt hammingNorm
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ((by decide : ∀ a:F,a≠0↔a=1) (w k)).trans (f (a k) (b k))
  rw [←eq]
  exact D.nonzero_check_lower T hr w wn ort

end Binary57.Chart
