import Binary57.Seven5Application
import Binary57.Seven5Geometry
namespace Binary57.LocalPrices.Seven5
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 1650000
variable {C:BinaryCode 57} {D:Chart C 6 2}

theorem no_seven5_model (M:MassModel D v) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=7) (empty:nonsing C=∅) : False := by
  let n (u:Word 2):ℕ:=(D.group (dotHom u)).card
  have p: List.Perm [n r01,n r10,n r11] [22,14,14] ∨ List.Perm [n r01,n r10,n r11] [18,18,14] :=
    (D.five_seven_frequency hk hd ev hf hi br hr empty (Or.inr m)).2 m
  have localFit (u:Word 2) (un:u≠0):Nonempty (Fit M S 1 u) :=
    fit M hk hd ev hi (by omega) S 1 u un (fun x _=>(parityGrid.1 x).2)
      (fun x z=>parityGrid.2 x (by simpa only [show (1:F)+1=0 by decide] using z))
  rcases p with p|p
  · have mem:22∈[n r01,n r10,n r11]:=p.mem_iff.mpr (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    obtain ⟨u,z,sz⟩:∃ u:Word 2,u≠0 ∧ n u=22:=by
      rcases mem with e|e|e
      · exact ⟨r01,by decide,e.symm⟩
      · exact ⟨r10,by decide,e.symm⟩
      · exact ⟨r11,by decide,e.symm⟩
    obtain ⟨A⟩:=localFit u z
    obtain ⟨j,jf⟩:=fit_form M A
    have e:=limit22 M hk hd ev hi br m z A j jf sz
    have ge:0≤∑ x:Word 5,evenExcess M S A.coeff x u :=
      Finset.sum_nonneg (fun x _=>local_nonneg M hd ev A x)
    have inList: j.val∈N22.survivors := (N22.checked j).2.1.mp (by omega)
    rw [show N22.survivors=[] by decide] at inList
    exact List.not_mem_nil inList
  · have mem (z:ℕ) (mz:z∈[n r01,n r10,n r11]):z=18 ∨ z=14:=by
      simpa using p.mem_iff.mp mz
    have a:=mem (n r01) (by simp)
    have b:=mem (n r10) (by simp)
    have c:=mem (n r11) (by simp)
    have sum:=p.sum_eq
    change n r01+(n r10+(n r11+0))=18+(18+(14+0)) at sum
    obtain ⟨u,w,z,nu,nw,nz,rot⟩ : ∃ u w z:Word 2,n u=18 ∧ n w=18 ∧ n z=14 ∧
        ((u=r01 ∧ w=r10 ∧ z=r11) ∨ (u=r10 ∧ w=r11 ∧ z=r01) ∨ (u=r11 ∧ w=r01 ∧ z=r10)) := by
      rcases (show (n r11=14 ∧ n r01=18 ∧ n r10=18) ∨ (n r01=14 ∧ n r10=18 ∧ n r11=18) ∨
          (n r10=14 ∧ n r11=18 ∧ n r01=18) by omega) with ⟨d,a,b⟩|⟨d,a,b⟩|⟨d,a,b⟩
      · exact ⟨r01,r10,r11,a,b,d,Or.inl ⟨rfl,rfl,rfl⟩⟩
      · exact ⟨r10,r11,r01,a,b,d,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
      · exact ⟨r11,r01,r10,a,b,d,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
    have nzs:u≠0 ∧ w≠0 ∧ z≠0:=by
      rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
    obtain ⟨A⟩:=localFit u nzs.1
    obtain ⟨B⟩:=localFit w nzs.2.1
    obtain ⟨C0⟩:=localFit z nzs.2.2
    obtain ⟨i,ia⟩:=fit_form M A
    obtain ⟨j,jb⟩:=fit_form M B
    obtain ⟨k,kc⟩:=fit_form M C0
    have pA:=limit18 M hk hd ev hi br m nzs.1 A i ia nu
    have pB:=limit18 M hk hd ev hi br m nzs.2.1 B j jb nw
    have pC:=limit14 M hk hd ev hi br m nzs.2.2 C0 k kc nz
    have nn {u:Word 2} (A:Fit M S 1 u) :0≤∑ x:Word 5,evenExcess M S A.coeff x u :=
      Finset.sum_nonneg (fun x _=>local_nonneg M hd ev A x)
    have mi:= (N18.checked i).2.1.mp (by have q:=nn A; omega)
    have mj:= (N18.checked j).2.1.mp (by have q:=nn B; omega)
    have mk:= (N14.checked k).2.1.mp (by have q:=nn C0; omega)
    have bits (x:Word 5) : poly A.coeff x+poly B.coeff x+poly C0.coeff x=0:=by
      rw [←normalized_bit A x (evenSlice x),←normalized_bit B x (evenSlice x),
        ←normalized_bit C0 x (evenSlice x)]
      have h:=three_bits M (S (x,1))
      rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact h
      · linear_combination h
      · linear_combination h
    have e:=joint_table i j k mi mj mk (by simpa only [ia,jb,kc] using bits)
    rw [←ia,←jb,←kc] at e
    have lb (x:Word 5) (_:x∈Finset.univ):
        added A.coeff B.coeff C0.coeff x≤
          evenExcess M S A.coeff x u+evenExcess M S B.coeff x w+evenExcess M S C0.coeff x z:=by
      unfold added
      split
      · rename_i con
        obtain ⟨v4,oa,ob,oc⟩:=con
        let t:=S (x,1)
        have ne:t≠0:=(parityGrid.1 x).1
        have d:∀ y:Word 2,y≠0→(D.halfMass (M.coord t) y:F)=0:=by
          have hu: (D.halfMass (M.coord t) u:F)=0:=(normalized_bit A x (evenSlice x)).trans oa
          have hw: (D.halfMass (M.coord t) w:F)=0:=(normalized_bit B x (evenSlice x)).trans ob
          have hz: (D.halfMass (M.coord t) z:F)=0:=(normalized_bit C0 x (evenSlice x)).trans oc
          intro y yn
          have eq : y=u ∨ y=w ∨ y=z := by
            rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
            all_goals exact (by revert yn y; decide)
          rcases eq with rfl|rfl|rfl <;> assumption
        have cap:=D.cap_mass_four hk hd ev hf hi br hr empty (M.coord t)
          (M.coord.map_ne_zero_iff.mpr ne) ((M.off t ne).trans v4)
        have h:=high_extra (M:=M) hd ev t ne v4 cap d
        dsimp only [t] at h
        simp only [evenExcess,evenLineBase,oa,ob,oc,ZMod.val_zero,Nat.cast_zero,mul_zero,sub_zero]
        rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
      · have a:=local_nonneg M hd ev A x
        have b:=local_nonneg M hd ev B x
        have c:=local_nonneg M hd ev C0 x
        omega
    have s:=Finset.sum_le_sum lb
    simp only [Finset.sum_add_distrib] at s
    omega

theorem no_seven_check5 (D:Chart C 6 2) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=7) (empty:nonsing C=∅)
    (w:Word 7) (ell:wt w=5) (ran:(D.siteEval m).range=(Binary60.dotLin w).ker) : False := by
  obtain ⟨M,_⟩:=Chart.SevenEval.five_mass_model D hk hd ev hf hi br hr m empty w ell ran
  exact no_seven5_model M hk hd ev hf hi br hr m empty

end Binary57.LocalPrices.Seven5
