import Binary57.NineTwoModel
import Binary57.NineGeneralTotals
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks NineTwoModel
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem no_nine_two (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) (two:(nonsing C).card=2):False := by
  obtain ⟨G,H,E,eg,eh,gh,ns,law,Vsum,w,mw,mass0⟩:=D.nine_two_zero_cut hk hd ev hf hi br hr m top two
  have B:=D.anis_split_pair ev E law
  have e1:D.quotientPair G.z (E (both2,w))=1:=by rw [←eg,B]; exact (by decide : ∀ w:Word 4,qPair xy both2+wPair 0 w=1) w
  have e2:D.quotientPair H.z (E (both2,w))=1:=by rw [←eh,B]; exact (by decide : ∀ w:Word 4,qPair yy both2+wPair 0 w=1) w
  have desc:=D.descends_from_two_with_zero hk hd ev br m G H gh _ e1 e2 mass0
  obtain ⟨uniform,r,c,model⟩:=D.nine_fourth_slice hk hd ev br m G H E eg eh law
  have FF (x:V):D.secParity (E x)=f r c x:=by
    rcases x with ⟨p,w⟩
    unfold f
    by_cases e:p=both2
    · subst p; simpa [add_assoc] using model w
    · simp only [e,ite_false,add_zero]; exact uniform p w e
  have suppEq (x:V):E x∈D.goodSupport ↔ f r c x=1:=by
    rw [goodSupport,Binary60.Low.mem_supp]
    change D.secParity (E x)≠0 ↔ _
    rw [FF]
    exact (by decide : ∀ x:F,x≠0 ↔ x=1) _
  have Qrule (x:V):D.qBase (E x)=NineTwoModel.Q x:=law _ _
  have hs : D.nSing=(sing r c).card:=by
    let E' : Word 4↪Word 6 := ⟨fun w=>E (both2,w),fun a b e=>congrArg Prod.snd (E.injective e)⟩
    have map_eq:(D.frameSites.filter (fun y=>D.qBase y=0))=(sing r c).map E':=by
      ext z
      obtain ⟨x,rfl⟩:=E.surjective z
      rw [Finset.mem_filter,frameSites,Finset.mem_erase,suppEq,E.map_ne_zero_iff,Qrule]
      constructor
      · rintro ⟨⟨nz,fone⟩,q⟩
        obtain ⟨w,mw,rfl⟩:=(singular_iff r c x nz).mp ⟨q,fone⟩
        exact Finset.mem_map.mpr ⟨w,mw,rfl⟩
      · intro h
        obtain ⟨w,mw,h⟩:=Finset.mem_map.mp h
        have a:x=(both2,w):=(E.injective h).symm
        have nz:x≠0:=fun r=> (by decide : both2≠0) (congrArg Prod.fst (a.symm.trans r))
        obtain ⟨q,f⟩:=(singular_iff r c x nz).mpr ⟨w,mw,a⟩
        exact ⟨⟨nz,f⟩,q⟩
    rw [nSing,map_eq,Finset.card_map]
  have gs : D.nNon=(nonsingModel r c).card:=by
    have map_eq : (D.frameSites.filter (fun y=>D.qBase y=1))=(nonsingModel r c).map E.toEquiv.toEmbedding:=by
      ext z
      obtain ⟨x,rfl⟩:=E.surjective z
      rw [Finset.mem_filter,frameSites,Finset.mem_erase,suppEq,E.map_ne_zero_iff,Qrule]
      constructor
      · rintro ⟨⟨_,f⟩,q⟩
        exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,f⟩,rfl⟩
      · intro p
        obtain ⟨y,hy,e⟩:=Finset.mem_map.mp p
        change E y=E x at e
        obtain rfl:=E.injective e
        obtain ⟨_,hq,hf⟩:=Finset.mem_filter.mp hy
        have nz:y≠0:=fun z=>by rw [z] at hq; exact (by decide : NineTwoModel.Q 0≠1) hq
        exact ⟨⟨nz,hf⟩,hq⟩
    rw [nNon,map_eq,Finset.card_map]
  have non (z:Word 6) (nz:z≠0) (u:Word 2):0≤D.ht z u:=
    height_nonneg_word hd ev _ (fun h=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h)))
  have evnon (w:Word 4):E (both2,w)≠0:=fun q=>
    (by decide : both2≠0) (congrArg Prod.fst (E.map_eq_zero_iff.mp q))
  have A4 (w:Word 4) (hw:w∈sing r c) : 4≤D.layerMass (E (both2,w)):=by
    let y:=E (both2,w)
    have f1:f r c (both2,w)=1:=(Finset.mem_filter.mp hw).2
    have low (u:Word 2):1≤D.ht y u:=by
      have eq:((D.ht y u:ℤ):F)=1:=(desc y u).trans ((FF (both2,w)).trans f1)
      have nn:=non y (evnon w) u
      by_contra! t
      rw [show D.ht y u=0 by omega,Int.cast_zero] at eq
      exact zero_ne_one eq
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun u _=>low u)
    change (∑ _u:Word 2,(1:ℤ))≤D.layerMass y at h
    rw [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 2)=4 by decide,nsmul_eq_mul,mul_one] at h
    exact h
  have h2:(sing r c).card≤2:=by
    have non' (w:Word 4):0≤D.layerMass (E (both2,w)):=Finset.sum_nonneg (fun u _=>non _ (evnon w) u)
    have s:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun w=>D.layerMass (E (both2,w)))
      (show sing r c⊆Omega4 from Finset.filter_subset _ _) (fun w _ _=>non' w)
    have e:=Finset.sum_le_sum A4
    rw [Finset.sum_const,nsmul_eq_mul] at e
    omega
  let T:=D.group 0
  let J:=T \ nonsing C
  let P (i:Fin 57):V:=E.symm (D.frequency i)
  have toT:nonsing C⊆T:=by
    intro i mi
    change i∈D.group 0
    rw [←marked_group D hr]
    exact (Finset.mem_filter.mp mi).1
  have len:J.card=7:=by rw [Finset.card_sdiff_of_subset toT,two,show T.card=9 from m]
  have mtype (i:Fin 57) (mi:i∈T):marked C i:=
    (Finset.mem_filter.mp (show i∈selected C from (marked_group D hr).symm ▸ mi)).2
  have fEq (i:Fin 57):E (P i)=D.frequency i:=E.apply_symm_apply _
  have rG:D.frequency G.p=G.z:=D.frequency_good hr G (mtype _ (toT (by rw [ns]; simp)))
  have rH:D.frequency H.p=H.z:=D.frequency_good hr H (mtype _ (toT (by rw [ns]; simp)))
  have pG:P G.p=(xy,0):=E.injective ((fEq _).trans (rG.trans eg.symm))
  have pH:P H.p=(yy,0):=E.injective ((fEq _).trans (rH.trans eh.symm))
  have pq (i:Fin 57) (mi:i∈J):NineTwoModel.Q (P i)=0:=by
    have t:=Finset.mem_sdiff.mp mi
    have ht:halfBit (rep C i).val=0:=
      (Binary60.Low.bitCases _).resolve_right (fun q=>t.2 (Finset.mem_filter.mpr ⟨(marked_group D hr).symm ▸ t.1,q⟩))
    have h:=D.q_descends hk ev (by omega) (D.coords.symm (rep C i)).1 (D.coords.symm (rep C i)).2
    rw [show D.word (D.coords.symm (rep C i)).1 (D.coords.symm (rep C i)).2=rep C i from D.coords.apply_symm_apply _] at h
    exact (Qrule _).symm.trans ((congrArg D.qBase (fEq i)).trans (h.symm.trans ht))
  have pn (i:Fin 57) (mi:i∈J):P i≠0:=fun a=>
    D.frequency_ne hf i (mtype i (Finset.mem_sdiff.mp mi).1) (by rw [←fEq,a,map_zero])
  have aConstSum (x:V):(D.aConst (E x):ℤ)=∑ i∈T,((polar (P i) x).val:ℤ):=by
    unfold aConst; rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro i mi
    rw [D.phase_frequency i (mtype i mi),←fEq i]
    exact congrArg (fun t:F=>(t.val:ℤ)) (B (P i).1 x.1 (P i).2 x.2)
  have a0:D.aConst (0:Word 6)=0:=by simp [aConst]
  have am :(∑ y∈D.frameSites,(D.aConst y:ℤ))=∑ i∈T,charge r c (P i) := by
    have off:=Finset.sum_erase_add (s:=D.goodSupport) (fun y=>(D.aConst y:ℤ)) D.goodSupport_zero
    have A : (∑ y∈D.frameSites,(D.aConst y:ℤ))=∑ y:Word 6,if y∈D.goodSupport then (D.aConst y:ℤ) else 0:=by
      rw [a0,Nat.cast_zero,add_zero] at off
      rw [←Finset.sum_filter]
      simpa only [frameSites,Finset.filter_mem_eq_inter,Finset.univ_inter] using off
    rw [A,←Equiv.sum_comp E.toEquiv]
    change (∑ x:V,if E x∈D.goodSupport then (D.aConst (E x):ℤ) else 0)=_
    simp only [suppEq,aConstSum]
    simp_rw [←Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    exact Finset.sum_filter _ _
  have split : (∑ y∈D.frameSites,(D.aConst y:ℤ))=
      (∑ i∈J,charge r c (P i)) + charge r c (xy,0)+charge r c (yy,0):=by
    have eq' := Finset.sum_sdiff (f:=fun i=>charge r c (P i)) toT
    change (∑ i∈J,charge r c (P i))+(∑ i∈nonsing C,charge r c (P i))=_ at eq'
    have p:G.p≠H.p:=by
      intro t
      rw [t] at pG
      exact (by decide : xy≠yy) (congrArg Prod.fst (pG.symm.trans pH))
    rw [am,←eq',ns,Finset.sum_pair p,pG,pH,add_assoc]
  have Cnt:(J.filter (fun i=>f r c (P i)=1)).card≤(sing r c).card:=by
    let map (i:Fin 57):Word 4:=(P i).2
    apply Finset.card_le_card_of_injOn map
    · intro i mi
      obtain ⟨mJ,ff⟩:=Finset.mem_filter.mp mi
      obtain ⟨w,mw,e⟩:=(singular_iff r c (P i) (pn i mJ)).mp ⟨pq i mJ,ff⟩
      change (P i).2∈sing r c
      rw [e]; exact mw
    · intro i mi j mj e
      obtain ⟨mI,fi⟩:=Finset.mem_filter.mp mi
      obtain ⟨mJ,fj⟩:=Finset.mem_filter.mp mj
      obtain ⟨w,mw,a⟩:=(singular_iff r c (P i) (pn i mI)).mp ⟨pq i mI,fi⟩
      obtain ⟨z,mz,b⟩:=(singular_iff r c (P j) (pn j mJ)).mp ⟨pq j mJ,fj⟩
      change (P i).2=(P j).2 at e
      rw [a,b] at e
      have c:P i=P j:=a.trans ((congrArg (fun w:Word 4=>(both2,w)) e).trans b.symm)
      apply D.frequency_inj hi i j (mtype i (Finset.mem_sdiff.mp mI).1) (mtype j (Finset.mem_sdiff.mp mJ).1)
      exact (fEq i).symm.trans ((congrArg E c).trans (fEq j))
  obtain ⟨A,L,t⟩:=D.nine_general_totals hk hd ev hf hi br hr m top two desc
  rw [hs,gs] at A L t
  have hB:0≤D.bHigh:=Finset.sum_nonneg (fun y _=>by unfold highFrame; split <;> omega)
  rcases profiles r c h2 with ⟨rfl,rfl,h,g⟩|⟨r0,rq,rfl,h,g⟩|⟨rq,rfl,h,g⟩
  · rw [h,g] at A L t
    rw [charge_zero_marks.1,charge_zero_marks.2] at split
    have x:=Finset.sum_le_sum (s:=J) (fun i mi=>charge_zero (P i) (pq i mi) (pn i mi))
    rw [Finset.sum_const,nsmul_eq_mul,len] at x
    have pos:0<∑ x:C,timeCount 8 x:=by omega
    obtain ⟨c,hc⟩ : ∃ c:C,tval c.val=8 := by
      by_contra! h
      exact (ne_of_gt pos) (by simp [timeCount,h])
    have B3:=lines_at_42 hk hd ev hf hi br top c hc
    omega
  · rw [h,g] at A L t
    obtain ⟨⟨p,q⟩,l⟩:=charge_seven r r0 rq
    rw [p,q] at split
    have x:=Finset.sum_le_sum (s:=J) (fun i mi=>l (P i) (pq i mi) (pn i mi))
    rw [Finset.sum_const,nsmul_eq_mul,len] at x
    omega
  · rw [h,g] at A L t
    obtain ⟨⟨p,q⟩,l⟩:=charge_five r rq
    rw [p,q] at split
    have x:=Finset.sum_le_sum (s:=J) (fun i mi=>l (P i) (pq i mi) (pn i mi))
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,len,←Finset.mul_sum,
      ←Finset.sum_filter,mul_one] at x
    omega
end Binary57.Chart
