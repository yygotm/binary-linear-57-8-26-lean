import Binary57.OddElevenFrameModel
import Binary57.FamilyEleven00Close
import Mathlib.Algebra.CharP.Pi

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2570000

private theorem block_label_cap (a b:Word 8) (Γ:Finset (Word 8))
    (G:ModelInput.FrameProperties Γ) (inc:twoWords a b⊆Γ) (k:Bool×Fin 4):
    ((Finset.univ:Finset (Fin 8)).filter (fun i=>blockLabel a b i=k)).card≤2:=by
  let S:Finset (Fin 8):=Finset.univ.filter (fun i=>blockLabel a b i=k)
  change S.card≤2
  by_contra! large
  obtain ⟨i,hi,j,hj,ij⟩:=Finset.one_lt_card.mp (show 1<S.card by omega)
  have c:({i,j}:Finset (Fin 8)).card<S.card:=by rw [Finset.card_pair ij]; exact large
  obtain ⟨l,hl,hn⟩:=Finset.exists_mem_notMem_of_card_lt_card c
  have hln:l≠i∧l≠j:=by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hn
  have a1:blockLabel a b i=k:=(Finset.mem_filter.mp hi).2
  have a2:blockLabel a b j=k:=(Finset.mem_filter.mp hj).2
  have a3:blockLabel a b l=k:=(Finset.mem_filter.mp hl).2
  have x:edge8 i j∈Γ:=inc ((edge_iff a b i j ij).mpr (a1.trans a2.symm))
  have y:edge8 j l∈Γ:=inc ((edge_iff a b j l hln.2.symm).mpr (a2.trans a3.symm))
  have z:edge8 i l∈Γ:=inc ((edge_iff a b i l hln.1.symm).mpr (a1.trans a3.symm))
  have e:edge8 i j+edge8 j l=edge8 i l:=by
    unfold edge8
    rw [add_assoc,←add_assoc (unit 8 j),CharTwo.add_self_eq_zero,zero_add]
  have ne:edge8 i j≠edge8 j l:=fun h=>by
    rw [h,CharTwo.add_self_eq_zero] at e
    exact G.nonzero (e.symm ▸ z)
  exact G.avoids _ x _ y ne (e.symm ▸ z)

private theorem count_caps (a b:Word 8) (Γ:Finset (Word 8))
    (G:ModelInput.FrameProperties Γ) (inc:twoWords a b⊆Γ) (j:Fin 4):
    shortCounts a b j≤2∧longCounts a b j≤2:=by
  have S (i:Fin 3):blockLabel a b (shortIndex i)=(true,label a b (shortIndex i)):=by fin_cases i <;> rfl
  have L (i:Fin 5):blockLabel a b (longIndex i)=(false,label a b (longIndex i)):=by fin_cases i <;> rfl
  have c1:Function.Injective shortIndex:=fun x y e=>Fin.ext (congrArg (fun i:Fin 8=>i.val) e)
  have c2:Function.Injective longIndex:=fun x y e=>Fin.ext (by have t:=congrArg Fin.val e; change 3+x.val=3+y.val at t; omega)
  constructor
  · let A:Finset (Fin 3):=Finset.univ.filter (fun i=>label a b (shortIndex i)=j)
    change A.card≤2
    rw [←Finset.card_image_of_injective _ c1]
    apply le_trans (Finset.card_le_card ?_) (block_label_cap a b Γ G inc (true,j))
    intro i m
    obtain ⟨x,h,rfl⟩:=Finset.mem_image.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(S x).trans (congrArg (true,·) (Finset.mem_filter.mp h).2)⟩
  · let A:Finset (Fin 5):=Finset.univ.filter (fun i=>label a b (longIndex i)=j)
    change A.card≤2
    rw [←Finset.card_image_of_injective _ c2]
    apply le_trans (Finset.card_le_card ?_) (block_label_cap a b Γ G inc (false,j))
    intro i m
    obtain ⟨x,h,rfl⟩:=Finset.mem_image.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L x).trans (congrArg (false,·) (Finset.mem_filter.mp h).2)⟩

theorem fixed_odd_eleven :
    (∀ x:Word 6,FamilyEleven00.data.form x=oddQ commonA commonB x) ∧
    (∀ x≠0,FamilyEleven00.data.mass x=FamilyEleven00.data.geometricHeight
      (oddMarks commonA commonB (insert 0 elevenFrame) elevenRoot false true) x):=by decide +kernel

theorem no_odd_eleven {C:BinaryCode 57} {D:Chart C 6 2}
    {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)} (H:ModelInput T L)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) (m:D.nConst=11)
    (ns:D.markSum≠0) (s:D.qBase D.markSum=1) (inj:Function.Injective T.eval)
    (Q:L→F) (dim:Module.finrank F L=4) (deg:degreeLE 2 Q) (qz:Q 0=0) (g:(∑ x:L,sign (Q x))= -4)
    (inc:∀ i:Fin 8,(∑ x:L,if Q x=0 then ((T.eval x.val i).val:ℤ) else 0)=2)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 5 p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 5 p):False:=by
  obtain ⟨p,pv,w6,q0⟩:=H.odd_mass_inside hk ev br hi hr empty inj 0 Q lawL lawO ns s
  have pg:p≠0:=fun e=>ns (pv.symm.trans (congrArg Subtype.val e))
  have all (x:L) (w:wt (H.value x)=2):Q x=0:=by
    have n:x.val≠D.markSum:=fun r=>by
      have t:x=p:=Subtype.ext (r.trans pv.symm)
      rw [t] at w
      change wt (H.value p)=6 at w6
      omega
    exact (H.odd_nonsingular_weights hk ev br hi hr empty 0 Q par lawL lawO x n).1 w
  let a:=blockEmbed H.u
  let b:=blockEmbed H.v
  let Γ:=H.singularFrame Q
  have F:=H.frame_properties Q dim deg qz g inc
  have reach:twoWords a b⊆Γ:=by
    intro x hx
    obtain ⟨on,w⟩:=(Finset.mem_filter.mp hx).2
    obtain ⟨z,rfl⟩:=(H.value_mem _).mpr on
    have n:z≠0:=fun e=>by rw [e,map_zero,show wt (0:Word 8)=0 by decide] at w; omega
    exact (H.singular_frame_mem Q z).mpr ⟨n,all z w⟩
  have domain:((Finset.univ:Finset L).filter (fun x=>wt (H.value x)=2)).image H.value=twoWords a b:=by
    ext x
    rw [Finset.mem_image]
    change _↔x∈Finset.univ.filter (fun w=>oddSpace a b w∧wt w=2)
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨z,zm,rfl⟩
      exact ⟨Finset.mem_univ _,(H.value_mem _).mp ⟨z,rfl⟩,(Finset.mem_filter.mp zm).2⟩
    · rintro ⟨_,on,w⟩
      obtain ⟨z,rfl⟩:=(H.value_mem _).mpr on
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩,rfl⟩
  have count:ChooseTwos (shortCounts a b)+ChooseTwos (longCounts a b)=3:=by
    rw [←two_words_card,←domain,Finset.card_image_of_injective _ H.value_inj]
    exact (H.frame_root_counts Q hk ev br hi hr empty 0 (by decide) F p pv ns w6 q0 par lawL lawO).2
  obtain ⟨v1,v2,v3,v4,v5,v6⟩:=block_counts_parity H.u H.v H.ort H.high
  have Lb:=eleven_labels (shortCounts a b) (longCounts a b)
    (short_total a b) (long_total a b) ⟨v1,v2,v3,v4,v5,v6,count_caps a b Γ F reach,count⟩
  obtain ⟨K,e,evK⟩:=H.normalized_labels commonA commonB (Lb.1.trans common_counts.1.symm)
    (Lb.2.1.trans common_counts.2.1.symm) (common_counts.2.2.symm ▸ Lb.2.2)
  have KF:ModelInput.FrameProperties (K.gamma Q):= (K.gamma_align Q H e evK).symm ▸ F.permute e
  have wc (x:L):wt (K.value x)=wt (H.value x):=(K.value_weight x).trans (H.value_weight x).symm
  obtain ⟨J,pJ,gJ⟩:=canonical_eleven_frame K Q KF p pg ((wc p).trans w6) q0
    (fun x w=>all x ((wc x).symm.trans w))
  have origin (x:L):Q x=1↔(J.value x∈insert 0 elevenFrame↔false=true):=gJ ▸ J.gamma_origin Q qz x
  obtain ⟨f,z⟩:=J.model_marks ev hf hi hr 5 Q (insert 0 elevenFrame) p pv false true (by decide)
    origin par lawL lawO
  rw [pJ] at z
  have form (x:Word 6):D.qBase (J.E x)=FamilyEleven00.data.form x:=(f x).trans (fixed_odd_eleven.1 x).symm
  obtain ⟨M,q⟩:=family_mass FamilyEleven00.data J.E
      (oddMarks commonA commonB (insert 0 elevenFrame) elevenRoot false true) form z fixed_odd_eleven.2 hk ev br hr m
  exact FamilyEleven00.no_model M hk hd ev hf hi br hr empty m top (q ▸ form)

end Binary57.EightOdd
