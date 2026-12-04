import Binary57.NineAux24NormalTriples
import Binary57.NineSingularModelOrbit
import Binary57.FamilyNine00Close
import Binary57.FamilyNine01Close

namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates LocalPrices
open NineSing28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2750000

def sum6 (wide:Bool):Word 7:=if wide then markedWide else markedNarrow
def omega6 (wide:Bool):Finset (Word 7):=if wide then selectedWide else selectedNarrow

def q6 (wide:Bool) (x:Word 6):F:=
  paritySeven x+(if pattern7 wide (evenSeven x) then 0 else 1)

def extra6 (wide:Bool) (x:Word 6):ℤ:=
  let w:=evenSeven x
  (wt w:ℤ)-2*(q6 wide x).val-
    (if pattern7 wide w then (if w∈omega6 wide then 4 else 0) else 2)+
    (if w=sum6 wide then 4 else 0)

def marks6 (wide:Bool):Finset (Word 6):=Finset.univ.filter (fun x=>x≠0∧extra6 wide x=4)

theorem fixed6_narrow :
    (∀ x:Word 6,FamilyNine00.data.form x=q6 false x) ∧
    (∀ x≠0,FamilyNine00.data.mass x=FamilyNine00.data.geometricHeight (marks6 false) x):=by decide +kernel

theorem fixed6_wide :
    (∀ x:Word 6,FamilyNine01.data.form x=q6 true x) ∧
    (∀ x≠0,FamilyNine01.data.mass x=FamilyNine01.data.geometricHeight (marks6 true) x):=by decide +kernel

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 7}
  {L:Submodule F (Word 6)} (H:CheckModel T L)

include H in
theorem no_rank_six_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9) (cap:∀ x:C,wt x.val≤42)
    (ns:D.markSum≠0) (s:D.qBase D.markSum=1)
    (Q:L→F) (deg:degreeLE 2 Q) (qz:Q 0=0) (dim:Module.finrank F L=4) (g:(∑ x:L,sign (Q x))=4)
    (inc:∀ i:Fin 7,(∑ x:L,if Q x=1 then ((T.eval x.val i).val:ℤ) else 0)=
                if ∃ x:L,T.eval x.val i=1 then 4 else 0)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 4 p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 4 p):False :=by
  have no:=D.mark_singular hk ev br hi hr empty D.markSum s
  have ms:=check_sum_in H ns s lawO no
  let j:L:=⟨D.markSum,ms⟩
  have st:=check_sum_two ns s ms Q lawL no
  obtain ⟨E,q,_⟩:=aux24_triple_partition (Q:=Q) deg qz dim g
  obtain ⟨U,qu,form,fu,su⟩:=normalized_pair_of_triples H Q E q inc
  have wj:wt (H.eval7 j)=2:=(H.eval7_weight j).trans st.1
  have sj:H.eval7 j∈U.words:=(qu j).mp st.2
  have inU (x:Word 7) (hx:x∈U.words):∃ y:L,H.eval7 y=x:=by
    rcases Finset.mem_union.mp hx with t|t
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp t
      have h:=form i
      exact (H.eval7_mem (U.first i)).mpr h.1
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp t
      exact (H.eval7_mem (U.second i)).mpr (form i).2
  have mem (x:Word 7) (hx:x∈U.words):sevenInside H.wide x:=(H.eval7_mem x).mp (inU x hx)
  have nz (x:Word 7) (hx:x∈U.words):x≠0:=by
    obtain ⟨y,rfl⟩:=inU x hx
    have h:Q y=1:=(qu y).mpr hx
    intro e
    have ne:y=0:=H.eval7_inj (e.trans H.eval7.map_zero.symm)
    rw [ne,qz] at h
    exact zero_ne_one h
  have two (x:Word 7) (hx:x∈U.words) (w:wt x=2):x=H.eval7 j:=by
    obtain ⟨y,rfl⟩:=inU x hx
    have ww:wt (T.eval y.val)=2:=(H.eval7_weight y).symm.trans w
    have e:=((weight_classes hk ev hi br hr empty Q par lawL y).1 ww).mp ((qu _).mpr hx)
    exact congrArg H.eval7 (Subtype.ext e)
  obtain ⟨p,inv,ps,pu⟩:∃ p:Equiv.Perm (Fin 7),
      (∀ x,sevenInside H.wide (Binary57.Cost.permute p x)↔sevenInside H.wide x) ∧
      Binary57.Cost.permute p (H.eval7 j)=sum6 H.wide ∧
      U.words.image (Binary57.Cost.permute p)=omega6 H.wide:=by
    rcases Finset.mem_union.mp sj with e|e
    · exact canonical_triples H.wide U (H.eval7 j) e wj mem nz two fu su
    · have eq:=exchange_words U
      simpa only [eq,sum6,omega6] using canonical_triples H.wide U.exchange (H.eval7 j) e wj
        (fun x m=>mem x (eq ▸ m)) (fun x m=>nz x (eq ▸ m)) (fun x m=>two x (eq ▸ m)) su fu
  obtain ⟨K,kw,ke⟩:=H.relabel_of p inv
  have ks:K.eval7 j=sum6 K.wide:=by rw [kw,ke,ps]
  have qK (y:L):Q y=1↔K.eval7 y∈omega6 K.wide:=by
    rw [qu y,kw,ke,←pu]
    constructor
    · intro k
      exact Finset.mem_image.mpr ⟨_,k,rfl⟩
    · intro k
      obtain ⟨x,m,e⟩:=Finset.mem_image.mp k
      exact ((Binary57.Cost.permute p).injective e) ▸ m
  have mk (x:Word 6):D.planeMarkMass (K.E x)=if x∈marks6 K.wide then 1 else 0:=by
    by_cases x0:x=0
    · rw [x0,map_zero,D.no_origin_mark hr hf]
      simp [marks6]
    have e:=D.aux24_recover_marks T L Q 4 lawL lawO (K.E x) (K.E.map_ne_zero_iff.mpr x0)
    have a:wt (T.eval (K.E x))=wt (evenSeven x):=by rw [←K.eval,Chart.ExcessEvaluation.coordinate_permute_wt]
    have atS:K.E x=D.markSum↔evenSeven x=sum6 K.wide:=by
      constructor
      · intro r
        rw [←K.eval x,←ks]
        exact congrArg (fun y=>Binary57.Cost.permute K.perm (T.eval y)) r
      · intro r
        have k:K.eval7 j=evenSeven x:=ks.trans r.symm
        apply check_injective K
        apply (Binary57.Cost.permute K.perm).injective
        exact (K.eval x).trans k.symm
    rw [a,show D.qBase (K.E x)=q6 K.wide x from K.form x,if_congr atS rfl rfl,
      show eps 4= -1 by decide] at e
    have eq:4*D.planeMarkMass (K.E x)=extra6 K.wide x:=by
      dsimp only [extra6]
      by_cases b:pattern7 K.wide (evenSeven x)
      · let k: L:=⟨K.E x,(K.inside x).mpr b⟩
        have kv:K.eval7 k=evenSeven x:=K.eval x
        have h:Q k=1↔evenSeven x∈omega6 K.wide:=by rw [←kv]; exact qK k
        rw [dif_pos k.property] at e
        rcases Binary60.Low.bitCases (Q k) with c|c
        · rw [show Q ⟨K.E x,k.property⟩=0 from c,ZMod.val_zero] at e
          rw [if_pos b,if_neg (fun r=>zero_ne_one (c.symm.trans (h.mpr r)))]
          by_cases r:evenSeven x=sum6 K.wide <;> simp only [r,ite_true,ite_false] at e ⊢ <;> omega
        · rw [show Q ⟨K.E x,k.property⟩=1 from c,ZMod.val_one] at e
          rw [if_pos b,if_pos (h.mp c)]
          by_cases r:evenSeven x=sum6 K.wide <;> simp only [r,ite_true,ite_false] at e ⊢ <;> omega
      · rw [dif_neg (fun r=>b ((K.inside x).mp r))] at e
        rw [if_neg b]
        by_cases r:evenSeven x=sum6 K.wide <;> simp only [r,ite_true,ite_false] at e ⊢ <;> omega
    have e':x∈marks6 K.wide↔extra6 K.wide x=4:=by simp [marks6,x0]
    rw [if_congr e' rfl rfl]
    rcases D.mark_mass_is_bit hi hr (K.E x) with z|z
    · rw [z,mul_zero] at eq
      rw [z,if_neg (fun e=>by omega)]
    · rw [z,mul_one] at eq
      rw [z,if_pos eq.symm]
  cases t:K.wide
  · have q (x:Word 6):D.qBase (K.E x)=FamilyNine00.data.form x:=(K.form x).trans (t ▸ (fixed6_narrow.1 x).symm)
    obtain ⟨M,z⟩:=family_mass FamilyNine00.data K.E (marks6 false) q (fun x=>t ▸ mk x) fixed6_narrow.2 hk ev br hr m
    exact FamilyNine00.no_model M hk hd ev hf hi br hr empty m cap (z ▸ q)
  · have q (x:Word 6):D.qBase (K.E x)=FamilyNine01.data.form x:=(K.form x).trans (t ▸ (fixed6_wide.1 x).symm)
    obtain ⟨M,z⟩:=family_mass FamilyNine01.data K.E (marks6 true) q (fun x=>t ▸ mk x) fixed6_wide.2 hk ev br hr m
    exact FamilyNine01.no_model M hk hd ev hf hi br hr empty m cap (z ▸ q)

end Binary57.NineAux24
