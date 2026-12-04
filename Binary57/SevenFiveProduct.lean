import Binary57.EvenFiveCoordinates
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open Binary57.Marks.StarFrame (Q4 modelPair)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def checkFive : Fin 5↪Fin 7:=⟨fun i=>#[0,1,2,3,6][i.val]!,by decide⟩
def free5 (j:Fin 2) : Fin 7:=(j.natAdd 4 : Fin 6).castSucc

noncomputable def freeMap (d:Fin 2→Word 6):Word 2→ₗ[F] Word 6:=
  combinePoints d

theorem freeMap_eval (d:Fin 2→Word 6) (x:Word 2):freeMap d x=x 0 • d 0+x 1 • d 1:=by
  rw [freeMap,combine_eq,Fin.sum_univ_two]

 
theorem five_product (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=7)
    (empty:nonsing C=∅) (e:Equiv.Perm (Fin 7)) (J:Word 6≃ₗ[F] Word 6)
    (law:∀ x,perm e (D.siteEval m (J x))=code 5 x) :
    let U := J.toLinearMap.comp (fourEmbed 5)
    let d := fun i:Fin 2=>D.markedAt m (e (free5 i))
    ∃ A:(Word 4×Word 2)≃ₗ[F] Word 6,
      (∀ x u,A (x,u)=U x+freeMap d u) ∧
      (∀ x u,D.qBase (A (x,u))=Q4 x+u 0*u 1) ∧
      (∀ x y,D.quotientPair (U x) (U y)=modelPair x y) ∧
      (∀ x u,D.quotientPair (U x) (freeMap d u)=0) ∧
      D.quotientPair (d 0) (d 1)=1 := by
  dsimp only
  let U := J.toLinearMap.comp (fourEmbed 5)
  let d (i:Fin 2):=D.markedAt m (e (free5 i))
  obtain ⟨f,p,inj⟩:=D.seven_four_form hk hd ev br m 5 (Or.inr rfl) e J law
  let W:Submodule F (Word 6):=(Isotropic.eval D.quotientPair U).ker
  obtain ⟨dim,gauss⟩:=D.seven_four_perp hk ev br U f inj
  have inW (i:Fin 2):d i∈W:=by
    change Isotropic.eval D.quotientPair U (d i)=0
    funext j
    change D.quotientPair (J (fourEmbed 5 (unit 4 j))) (d i)=0
    rw [four_embed_unit,show D.quotientPair (J (unit 6 (fourAxis 5 j))) (d i)=
      D.quotientPair (d i) (J (unit 6 (fourAxis 5 j))) from dot_comm _ _]
    rw [←D.markedAt_eval m hr]
    have t:=congrFun (law (unit 6 (fourAxis 5 j))) (free5 i)
    exact t.trans ((by decide : ∀ j:Fin 4,∀ i:Fin 2,code 5 (unit 6 (fourAxis 5 j)) (free5 i)=0) j i)
  have dz (i:Fin 2):d i≠0:=D.markedAt_ne m hf hr _
  have dq (i:Fin 2):D.qBase (d i)=0:=D.markedAt_q m hk ev (by omega) hr empty _
  have dn:d 0≠d 1:=by
    intro eq
    have h:free5 0=free5 1:=e.injective (D.markedAt_inj m hi hr eq)
    exact (by decide : free5 0≠free5 1) h
  let H:Word 2→ₗ[F] Word 6:=freeMap d
  have sub: H.range≤W:=by
    rintro _ ⟨x,rfl⟩
    change freeMap d x∈W
    rw [freeMap_eval]
    exact W.add_mem (W.smul_mem _ (inW 0)) (W.smul_mem _ (inW 1))
  let F0:=H.codRestrict W (fun x=>sub ⟨x,rfl⟩)
  have inject:Function.Injective F0:=by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h:freeMap d x=0:=congrArg Subtype.val hx
    rw [freeMap_eval] at h
    have cases (y:Word 2):∀ i:Fin 2,i=0 ∨ i=1:=by decide
    rcases Binary60.Low.bitCases (x 0) with a|a <;> rcases Binary60.Low.bitCases (x 1) with b|b
    · funext i
      rcases cases x i with rfl|rfl <;> assumption
    · rw [a,b,zero_smul,one_smul,zero_add] at h
      exact False.elim (dz 1 h)
    · rw [a,b,one_smul,zero_smul,add_zero] at h
      exact False.elim (dz 0 h)
    · rw [a,b,one_smul,one_smul] at h
      exact False.elim (dn ((add_eq_zero_iff_eq _ _).mp h))
  have onto:Function.Surjective F0:=LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (by rw [LinearMap.finrank_range_of_inj inject,dim,Module.finrank_fin_fun]))
  let E:Word 2≃ₗ[F] W:=LinearEquiv.ofBijective F0 ⟨inject,onto⟩
  let A: (Word 4×Word 2)≃ₗ[F] Word 6:=
    ((LinearEquiv.refl F (Word 4)).prodCongr E).trans (splitNondeg D.quotientPair U inj)
  have comm (x:Word 4) (u:Word 2):A (x,u)=U x+freeMap d u:=rfl
  have orth (x:Word 4) (u:Word 2):D.quotientPair (U x) (freeMap d u)=0:=by
    have t:Isotropic.eval D.quotientPair U (freeMap d u)=0:=sub ⟨u,rfl⟩
    rw [show D.quotientPair (U x) (freeMap d u)=D.quotientPair (freeMap d u) (U x) from dot_comm _ _,
      eval_total D.quotientPair U (fun x y=>dot_comm _ _),t]
    simp [dot]
  have qfree (u:Word 2):
      D.qBase (freeMap d u)=u 0*u 1*D.quotientPair (d 0) (d 1) := by
    rw [freeMap_eval]
    rcases Binary60.Low.bitCases (u 0) with a|a <;> rcases Binary60.Low.bitCases (u 1) with b|b
    all_goals simp only [a,b,one_smul,zero_smul,zero_add,add_zero,zero_mul,mul_zero,one_mul,
      dq,show D.qBase 0=0 by simp [qBase,halfBit]]
    rw [D.base_add_symm ev,dq,dq,zero_add,zero_add]
  have good:D.quotientPair (d 0) (d 1)=1:=by
    rcases Binary60.Low.bitCases (D.quotientPair (d 0) (d 1)) with b|b
    · have h:=Equiv.sum_comp E.toEquiv (fun x:W=>sign (D.qBase x.val))
      change (∑ u:Word 2,sign (D.qBase (freeMap d u)))=(∑ u:W,sign (D.qBase u.val)) at h
      rw [gauss] at h
      simp [qfree,b,show sign (0:F)=1 by decide] at h
    · exact b
  have q (x:Word 4) (u:Word 2):D.qBase (A (x,u))=Q4 x+u 0*u 1:=by
    rw [comm,D.base_add_symm ev,f,orth,add_zero,qfree,good,mul_one]
  exact ⟨A,comm,q,p,orth,good⟩
end Binary57.Chart.SevenEval
