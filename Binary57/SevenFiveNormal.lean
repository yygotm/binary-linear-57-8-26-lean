import Binary57.SevenFiveProduct
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open Binary57.Marks.StarFrame (Q4 modelPair)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def ref5 (i:Fin 5):Word 4×Word 2 :=
  (point5 i,![if i.val<2 then 1 else 0,if 2 ≤ i.val ∧ i.val<4 then 1 else 0])

theorem five_normal (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=7)
    (empty:nonsing C=∅) (e:Equiv.Perm (Fin 7)) (J:Word 6≃ₗ[F] Word 6)
    (law:∀ x,perm e (D.siteEval m (J x))=code 5 x) :
    ∃ (R:Equiv.Perm (Fin 5)) (K:(Word 4×Word 2)≃ₗ[F] Word 6),
      (∀ i:Fin 5,K (ref5 i)=D.markedAt m (e (checkFive (R i)))) ∧
      (∀ i:Fin 2,K (0,unit 2 i)=D.markedAt m (e (free5 i))) ∧
      ∀ x u,D.qBase (K (x,u))=Q4 x+u 0*u 1 := by
  let U:=J.toLinearMap.comp (fourEmbed 5)
  let z (i:Fin 7):=D.markedAt m (e i)
  let d (i:Fin 2):=z (free5 i)
  obtain ⟨A,comm,Q,polar,ort,bd⟩:=five_product D hk hd ev hf hi br hr m empty e J law
  have evA (i:Fin 7) (x:Word 6):D.quotientPair (z i) (J x)=code 5 x i:=by
    have h:=congrFun (law x) i
    change (D.siteEval m (J x)) (e i)=_ at h
    rwa [D.markedAt_eval m hr] at h
  have entry (i:Fin 5) (x:Word 4):D.quotientPair (z (checkFive i)) (U x)=E5 x i:=by
    exact (evA _ _).trans ((by decide +kernel : ∀ i:Fin 5,∀ x:Word 4,code 5 (fourEmbed 5 x) (checkFive i)=E5 x i) i x)
  have free (i:Fin 2):A (0,unit 2 i)=d i:=by
    rw [comm,map_zero,zero_add,freeMap_eval]
    fin_cases i <;> simp [unit,d,z]
  have B (x y:Word 4) (a b:Word 2):
      D.quotientPair (A (x,a)) (A (y,b))=modelPair x y+a 0*b 1+a 1*b 0 := by
    have h:=Q (x+y) (a+b)
    change D.qBase (A ((x,a)+(y,b)))=Q4 (x+y)+(a+b) 0*(a+b) 1 at h
    rw [map_add,D.base_add_symm ev,Q,Q] at h
    have g:Q4 (x+y)=Q4 x+Q4 y+modelPair x y:=
      (by decide +kernel : ∀ x y:Word 4,Q4 (x+y)=Q4 x+Q4 y+modelPair x y) x y
    simp only [g,Pi.add_apply] at h
    linear_combination h
  let a (i:Fin 2):Word 4:=(A.symm (J (unit 6 (i.natAdd 4)))).1
  let b (i:Fin 2):Word 2:=(A.symm (J (unit 6 (i.natAdd 4)))).2
  have unitFree (i:Fin 2):A (a i,b i)=J (unit 6 (i.natAdd 4)):=A.apply_symm_apply _
  have bEq (i:Fin 2):b i=unit 2 (1-i):=by
    funext j
    have val (u:Fin 2):D.quotientPair (d u) (J (unit 6 (i.natAdd 4)))=(if u=i then 1 else 0):=
      (evA _ _).trans ((by decide : ∀ u i:Fin 2,code 5 (unit 6 (i.natAdd 4)) (free5 u)=(if u=i then 1 else 0)) u i)
    have p:=val (1-j)
    rw [←unitFree,←free,B] at p
    have z:∀ x:Word 4,modelPair 0 x=0:=by decide
    simp only [z,zero_add] at p
    rcases (by decide : ∀ i:Fin 2,i=0 ∨ i=1) j with rfl|rfl
    · change (0:F)*(b i) 1+1*(b i) 0=(if (1:Fin 2)=i then 1 else 0) at p
      simp only [zero_mul,one_mul,zero_add] at p
      exact p.trans ((by decide : ∀ i:Fin 2,(if (1:Fin 2)=i then (1:F) else 0)=unit 2 (1-i) 0) i)
    · change (1:F)*(b i) 1+0*(b i) 0=(if (0:Fin 2)=i then 1 else 0) at p
      simp only [zero_mul,one_mul,add_zero] at p
      exact p.trans ((by decide : ∀ i:Fin 2,(if (0:Fin 2)=i then (1:F) else 0)=unit 2 (1-i) 1) i)
  have aq (i:Fin 2):Q4 (a i)=1:=by
    have nz:J (unit 6 (i.natAdd 4))≠0:=J.map_ne_zero_iff.mpr
      ((by decide : ∀ i:Fin 2,unit 6 (i.natAdd 4)≠0) i)
    have wt:wt (D.siteEval m (J (unit 6 (i.natAdd 4))))≤2:=by
      rw [←wt_perm e (D.siteEval m (J (unit 6 (i.natAdd 4)))),law]
      exact (by decide : ∀ i:Fin 2,wt (code 5 (unit 6 (i.natAdd 4)))≤2) i
    have val:=D.seven_low_words m hk hd ev (by omega) _ nz wt
    rw [←unitFree,Q,bEq] at val
    rw [((by decide : ∀ i:Fin 2,unit 2 i 0*unit 2 i 1=0) (1-i)),add_zero] at val
    exact val
  let P (i:Fin 5):Word 4×Word 2:=A.symm (z (checkFive i))
  have PE (i:Fin 5):A ((P i).1,(P i).2)=z (checkFive i):=A.apply_symm_apply _
  have P1 (i:Fin 5):(P i).1=point5 i:=by
    have g (x:Word 4):modelPair (P i).1 x=modelPair (point5 i) x:=by
      have f:=entry i x
      have ux:A (x,0)=U x:=by rw [comm,map_zero,add_zero]
      rw [←PE i,←ux,B] at f
      simpa only [Pi.zero_apply,mul_zero,add_zero,point5_pair] using f
    apply (by decide +kernel : Function.Injective (fun y:Word 4=>fun x:Word 4=>modelPair y x))
    exact funext g
  have P2 (i:Fin 5) (j:Fin 2):(P i).2 j=E5 (a j) i:=by
    have law :=evA (checkFive i) (unit 6 (j.natAdd 4))
    rw [←PE i,←unitFree,B,P1,bEq,point5_pair] at law
    have zero:code 5 (unit 6 (j.natAdd 4)) (checkFive i)=0:=
      (by decide : ∀ i:Fin 5,∀ j:Fin 2,code 5 (unit 6 (j.natAdd 4)) (checkFive i)=0) i j
    rw [zero] at law
    have h (b:Word 2) (j:Fin 2):b 0*unit 2 (1-j) 1+b 1*unit 2 (1-j) 0=b j:=
      (by decide : ∀ b:Word 2,∀ j:Fin 2,b 0*unit 2 (1-j) 1+b 1*unit 2 (1-j) 0=b j) b j
    rw [add_assoc,h] at law
    exact ((by decide : ∀ a b:F,a+b=0→a=b) _ _ law).symm
  have no (i:Fin 5):E5 (a 0) i*E5 (a 1) i=0:=by
    have z0:=D.markedAt_q m hk ev (by omega) hr empty (e (checkFive i))
    change D.qBase (z (checkFive i))=0 at z0
    rw [←PE,Q,P1,point5_zero,zero_add,P2,P2] at z0
    exact z0
  obtain ⟨R,r1,r2⟩:=disjoint_pair_relabel (E5 (a 0)) (E5 (a 1)) (weight_if_one _ (aq 0)) (weight_if_one _ (aq 1)) no
  let K:=((relabelEven R).prodCongr (LinearEquiv.refl F (Word 2))).trans A
  have app (x:Word 4) (u:Word 2):K (x,u)=A (relabelEven R x,u):=rfl
  refine ⟨R,K,fun i=>?_,fun i=>?_,fun x u=>?_⟩
  · change K (point5 i,(ref5 i).2)=z (checkFive (R i))
    rw [app,point5_relabel,←PE,P1]
    apply congrArg (fun u:Word 2=>A (point5 (R i),u))
    funext j
    rw [P2]
    fin_cases j
    · exact (r1 i).symm
    · exact (r2 i).symm
  · rw [app,map_zero,free]
  · rw [app,Q,q_relabel]
end Binary57.Chart.SevenEval
