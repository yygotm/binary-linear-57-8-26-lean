import Binary57.SevenFour
import Binary57.SevenSix
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def checkThree : Fin 3↪Fin 7:=⟨fun i=>#[0,1,6][i.val]!,by decide⟩

theorem seven_check_not_three (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=7)
    (w:Word 7) (three:wt w=3) (ran:(D.siteEval m).range=(Binary60.dotLin w).ker)
    (empty:nonsing C=∅) : False := by
  obtain ⟨e,J,com⟩:=SevenEval.site_model D hk hd ev (by omega) m w (by omega) ran
  rw [three] at com
  let U:=J.toLinearMap.comp (fourEmbed 3)
  obtain ⟨q,_,inj⟩:=D.seven_four_form hk hd ev br m 3 (Or.inl rfl) e J com
  let W:Submodule F (Word 6):=(Isotropic.eval D.quotientPair U).ker
  obtain ⟨dim,gauss⟩:=D.seven_four_perp hk ev br U q inj
  let z (i:Fin 3):Word 6:=D.markedAt m (e (checkThree i))
  have q0 (i:Fin 3):D.qBase (z i)=0:=D.markedAt_q m hk ev (by omega) hr empty _
  have nz (i:Fin 3):z i≠0:=D.markedAt_ne m hf hr _
  have zinj:Function.Injective z:=(D.markedAt_inj m hi hr).comp (e.injective.comp checkThree.injective)
  have zperp (i:Fin 3):z i∈W:=by
    change Isotropic.eval D.quotientPair U (z i)=0
    funext a
    change D.quotientPair (J (fourEmbed 3 (unit 4 a))) (z i)=0
    rw [four_embed_unit,show D.quotientPair (J (unit 6 (fourAxis 3 a))) (z i)=
      D.quotientPair (z i) (J (unit 6 (fourAxis 3 a))) from dot_comm _ _]
    rw [←D.markedAt_eval m hr]
    have p:=congrFun (com (unit 6 (fourAxis 3 a))) (checkThree i)
    change D.siteEval m (J (unit 6 (fourAxis 3 a))) (e (checkThree i))=_
    exact p.trans ((by decide : ∀ a:Fin 4,∀ i:Fin 3,SevenEval.code 3 (unit 6 (fourAxis 3 a)) (checkThree i)=0) a i)
  let S:Finset W:=Finset.univ.filter (fun x=>D.qBase x.val=0)
  have Wcard : Fintype.card W=4:=by
    rw [Module.card_eq_pow_finrank (K:=F),dim,show Fintype.card F=2 by decide]
    decide
  have row (x:W):sign (D.qBase x.val)=2*(if D.qBase x.val=0 then (1:ℤ) else 0)-1:=
    (by decide : ∀ a:F,sign a=2*(if a=0 then (1:ℤ) else 0)-1) _
  change (∑ x:W,sign (D.qBase x.val))=2 at gauss
  simp only [row,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Wcard,mul_one] at gauss
  change 2*(S.card:ℤ)-4=2 at gauss
  have S3:S.card=3:=by omega
  have mem:(0:W)∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change D.qBase 0=0; simp [qBase,halfBit]⟩
  let T:=S.erase 0
  have Tcard:T.card=2:=by rw [show T=S.erase 0 from rfl,Finset.card_erase_of_mem mem,S3]
  let M (i:Fin 3):T := ⟨⟨z i,zperp i⟩,Finset.mem_erase.mpr ⟨
    fun e=>nz i (congrArg Subtype.val e),Finset.mem_filter.mpr ⟨Finset.mem_univ _,q0 i⟩⟩⟩
  have B:=Fintype.card_le_of_injective M (fun i j a=>zinj (congrArg (fun x:T=>x.val.val) a))
  rw [Fintype.card_fin,Fintype.card_coe,Tcard] at B
  omega

theorem seven_check_shortlist (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=7)
    (empty:nonsing C=∅) :
    ∃ w:Word 7,(wt w=4 ∨ wt w=5) ∧ (D.siteEval m).range=(Binary60.dotLin w).ker := by
  obtain ⟨w,lo,ran⟩:=D.seven_check hk hd ev hf hi br hr m
  have cap:wt w≤7:= (by decide +kernel : ∀ x:Word 7,wt x≤7) w
  refine ⟨w,?_,ran⟩
  by_contra! g
  rcases (show wt w=3 ∨ wt w=6 ∨ wt w=7 by omega) with three|six|seven
  · exact D.seven_check_not_three hk hd ev hf hi br hr m w three ran empty
  · exact D.seven_check_not_six hk hd ev hf br hr m w six ran empty
  · have eq:w=(fun _=>1 : Word 7):=(by decide : ∀ x:Word 7,wt x=7→x=(fun _=>1)) w seven
    exact D.seven_check_not_all hk hd ev br m (eq ▸ ran)
end Binary57.Chart
