import Binary57.SixSingFrameProjection

namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation EvenFourCycle
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2520000

def encodeL : Word 4→ₗ[F] Word 6 where
  toFun w:=![w 0,w 0,w 1,w 2,w 3,w 1+w 2+w 3]
  map_add' :=by decide +kernel
  map_smul' :=by decide +kernel

def decodeL (w:Word 6):Word 4:=![w 0,w 2,w 3,w 4]

theorem encodeL_inv : ∀ w,decodeL (encodeL w)=w:=by decide +kernel

theorem encodeL_inj:Function.Injective encodeL:=fun _ _ eq=>
  (encodeL_inv _).symm.trans ((congrArg decodeL eq).trans (encodeL_inv _))

theorem encodeL_mem : ∀ w,encodeL w∈evenCuts:=by decide +kernel

def firstBlock := ({0,1}:Finset (Fin 6))

def frameCanonical (big:Bool):Finset (Word 6):=
  insert 1 (crossing.image (fun t=>
    evenFourEmbed t+(if decide (t=edge4 0 2)!=big then (1:Word 6) else 0)))

def qCanonical (big:Bool) (w:Word 4):F:=
  if w=0∨encodeL w∈frameCanonical big then 0 else 1

def qSixCanonical (big:Bool) (r:Word 2) (w:Word 4):F:=hyper r+qCanonical big w

def evalSixCanonical (r:Word 2) (w:Word 4):Word 6:=encodeL w+r 1 • referenceSix

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6}
  (H:SixSingRankFive D T)

theorem change_reference (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (odd:∀ x,2∣wt (T.eval x)) (p:Equiv.Perm (Fin 6))
    (pfix:Binary57.Cost.permute p firstPair=firstPair):
    ∃ H':SixSingRankFive D T,
      H'.z=H.z ∧
      (∀ x,Binary57.Cost.permute H'.e x=Binary57.Cost.permute p (Binary57.Cost.permute H.e x)) ∧
      H'.Fm=H.Fm.image (Binary57.Cost.permute p) :=by
  let e:=p.trans H.e
  let P:=Binary57.Cost.permute e
  have comp (x:Word 6):P x=Binary57.Cost.permute p (Binary57.Cost.permute H.e x):=rfl
  have ep (x:Word 6):D.quotientPair H.z x=dot (P (T.eval x)) firstPair:=by
    rw [H.pairLaw,comp]
    have f:=coordinate_permute_dot p (Binary57.Cost.permute H.e (T.eval x)) firstPair
    rw [pfix] at f
    exact f.symm
  have ran:=D.six_eval_range T
  have rr:Module.finrank F T.eval.range=5:=by
    have t:=T.eval.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at t
    have one:T.eval.ker=F ∙ H.z:=by
      ext w
      rw [H.ker]
      constructor
      · rintro (rfl|rfl)
        · exact Submodule.zero_mem _
        · exact Submodule.mem_span_singleton_self _
      · intro b
        obtain ⟨a,h⟩:=Submodule.mem_span_singleton.mp b
        rcases Binary60.Low.bitCases a with e|e <;> simp [e] at h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    rw [one,finrank_span_singleton H.zn] at t
    omega
  have w:P.symm referenceSix∈T.eval.range:=by
    rw [ran rr odd,mem_evenSix]
    have a:=coordinate_permute_wt e (P.symm referenceSix)
    change wt (P (P.symm referenceSix))=_ at a
    rw [P.apply_symm_apply,show wt referenceSix=2 by decide] at a
    exact a ▸ (by decide : 2∣2)
  obtain ⟨r,r0⟩:=w
  have rE:P (T.eval r)=referenceSix:=by rw [r0,P.apply_symm_apply]
  have pR:D.quotientPair H.z r=1:=by rw [ep,rE]; decide
  have z0:D.qBase H.z=0:=by rw [←H.Ez,H.form]; decide
  let r':=if D.qBase r=0 then r else r+H.z
  have qr:D.qBase r'=0:=by
    by_cases b:D.qBase r=0
    · rwa [show r'=r from if_pos b]
    · have q1:D.qBase r=1:=(Binary60.Low.bitCases _).resolve_left b
      rw [show r'=r+H.z from if_neg b,D.base_add ev,q1,z0,pR,add_zero,CharTwo.add_self_eq_zero]
  have vR:P (T.eval r')=referenceSix:=by
    unfold r'
    split_ifs with b
    · exact rE
    · rw [map_add,LinearMap.mem_ker.mp ((H.ker _).mpr (Or.inr rfl)),add_zero,rE]
  have pr':D.quotientPair H.z r'=1:=by rw [ep,vR]; decide
  obtain ⟨E,E0,E1,q⟩:=D.hyperbolic_split4 hk ev br hr H.z r' z0 qr pr'
  let J:SixSingRankFive D T:=⟨H.z,H.zn,H.ker,e,r',vR,ep,E,E0,E1,q⟩
  refine ⟨J,rfl,comp,?_⟩
  have jprop (G:SixSingRankFive D T) (x:Word 6) (px:D.quotientPair G.z x=0):
      (Binary57.Cost.permute G.e (T.eval x)∈G.Fm)↔T.eval x≠0∧D.qBase x=0:=by
    obtain ⟨⟨a,b⟩,rfl⟩:=G.E.surjective x
    have z: a 1=0:=by
      rw [G.pairLaw,G.eval_chart,show dot (G.evalSection b+a 1 • referenceSix) firstPair=
        dot (G.evalSection b) firstPair+a 1 from
        (by decide +kernel : ∀ w:Word 6,∀ j:F,dot (w+j • referenceSix) firstPair=dot w firstPair+j) _ _,
        G.section_check ev,zero_add] at px
      exact px
    have f:hyper a=0:=(by decide : ∀ r:Word 2,r 1=0→hyper r=0) a z
    rw [G.eval_chart,z,zero_smul,add_zero,G.form,f,zero_add]
    have h:(G.evalSection b≠0↔T.eval (G.E (a,b))≠0):=by
      have ee:=G.eval_chart a b
      rw [z,zero_smul,add_zero] at ee
      rw [←ee]
      exact not_congr (Binary57.Cost.permute G.e).map_eq_zero_iff
    rw [←h]
    have hn:G.evalSection b≠0↔b≠0:=not_congr (show G.evalSection b=0↔b=0 from
      ⟨fun e=>G.section_injective (e.trans G.evalSection.map_zero.symm),fun e=>by rw [e,map_zero]⟩)
    rw [hn]
    constructor
    · intro hb
      obtain ⟨s,hs,sb⟩:=Finset.mem_image.mp hb
      obtain rfl:=G.section_injective sb
      exact (Finset.mem_filter.mp hs).2
    · intro ⟨n,e⟩
      exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,e⟩,rfl⟩
  ext y
  constructor
  · intro hy
    obtain ⟨b,bh,rfl⟩:=Finset.mem_image.mp hy
    let x:=J.E (0,b)
    have check:D.quotientPair H.z x=0:=by rw [←show J.z=H.z from rfl,J.pairLaw,show P (T.eval x)=J.evalSection b from rfl,J.section_check ev]
    have jj:Binary57.Cost.permute J.e (T.eval x)∈J.Fm:=hy
    have hh:Binary57.Cost.permute H.e (T.eval x)∈H.Fm:=(jprop H x check).mpr ((jprop J x check).mp jj)
    exact Finset.mem_image.mpr ⟨_,hh,rfl⟩
  · intro h
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨b,bh,rfl⟩:=Finset.mem_image.mp hw
    let x:=H.E (0,b)
    have check:D.quotientPair H.z x=0:=by
      rw [H.pairLaw]
      change dot (H.evalSection b) firstPair=0
      exact H.section_check ev b
    have mem:Binary57.Cost.permute H.e (T.eval x)∈H.Fm:=hw
    exact (jprop J x check).mpr ((jprop H x check).mp mem)

end Binary57.Chart.SixSingRankFive
