import Binary57.ThirteenTranslatedData
import Binary57.EvenLossExcess
import Binary57.SingularProduct
import Binary57.LargeFrequencies
namespace Binary57.LocalPrices.ThirteenTranslated
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem shift_degree {n k:ℕ} (f:Word n→F) (d:degreeLE k f) (a:Word n) :
    degreeLE k (fun x=>f (x+a)) := by
  induction k generalizing f with
  | zero =>
    intro v x
    change f (x+v+a)-f (x+a)=0
    rw [add_assoc x v a,add_comm v a,←add_assoc]
    exact d v (x+a)
  | succ k IH =>
    intro u
    have e:diff u (fun x=>f (x+a))=fun x=>diff u f (x+a):=by
      funext y
      change f (y+u+a)-f (y+a)=f (y+a+u)-f (y+a)
      rw [add_assoc y u a,add_comm u a,←add_assoc]
    rw [e]
    exact IH (diff u f) (d u)

variable {C:BinaryCode 57} {D:Chart C 6 2}

 

theorem no_translated_model (E:Word 6≃ₗ[F] Word 6) (o:Word 6) (mo:o∈pointsA)
    (shape:∀ x:Word 6,x≠o→D.layerMass (E (x+o))=v x)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (m:D.nConst=13) : False := by
  have oo:v o=2:=if_pos mo
  let M:MassModel D (fun x=>v (x+o)) :=
    ⟨E,fun x nz=>by
      have r:x+o≠o:=by intro h; apply nz; exact add_right_cancel (h.trans (zero_add _).symm)
      have eq:(x+o)+o=x:=by rw [add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,add_zero]
      simpa only [eq] using shape (x+o) r⟩
  let G (a:Word 2) (x:Word 6):F:=D.halfMass (E (x+o)) a
  let n (a:Word 2):ℕ:=(D.group (dotHom a)).card
  let L (a:Word 2) (x:Word 6):ℤ:=D.loss (E (x+o)) a
  have import_loss (f:Word 6→ℤ) :
      (∑ x∈Finset.univ.erase 0,f (x+o))=∑ x∈Finset.univ.erase o,f x := by
    have h:=Equiv.sum_comp (Equiv.addRight o) f
    have A:=Finset.sum_erase_add (s:=Finset.univ) (fun x=>f (x+o)) (Finset.mem_univ 0)
    have B:=Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ o)
    rw [zero_add] at A
    change (∑ x:Word 6,f (x+o))=∑ x:Word 6,f x at h
    rw [h,←B] at A
    omega
  have square':(∑ x∈Finset.univ.erase o,(v x)^2)=300:=by
    have h:=Finset.sum_erase_add (s:=Finset.univ) (fun x=>(v x)^2) (Finset.mem_univ o)
    rw [square,oo] at h
    omega
  have budgets (a:Word 2) (ne:a≠0) (sz:n a=16 ∨ n a=12) :
      (∑ x∈Finset.univ.erase o,L a x)=if n a=16 then 27 else 36 := by
    have b:=M.loss_total hk ev hi (by omega) a ne
    change 16*(∑ x∈Finset.univ.erase 0,D.loss (E x) a)=
      4*(∑ x∈Finset.univ.erase 0,(v (x+o))^2)-64*(n a:ℤ)+(n a:ℤ)^2 at b
    rw [import_loss (fun x=>(v x)^2),square'] at b
    have e:=import_loss (L a)
    have t (x:Word 6):L a (x+o)=D.loss (E x) a:=by
      unfold L
      rw [add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,add_zero]
    simp only [t] at e
    rw [e] at b
    rcases sz with r|r <;> rw [r] at b ⊢ <;> norm_num at b ⊢ <;> omega
  have origin (a:Word 2) (ne:a≠0) (sz:n a=16 ∨ n a=12) :
      G a o=if n a=16 then 1 else 0 := by
    have d:D.layerMass 0= -6:=by
      have z:=D.heights_plane hk ev (by omega) 0
      change 2*D.layerMass 0=_ at z
      rw [m,show D.qBase 0=0 by simp [qBase,halfBit],show D.aConst 0=0 by simp [aConst]] at z
      norm_num at z; omega
    have h:=M.parity_origin hk ev (by omega) a ne
    rw [d] at h
    change 4*D.halfMass (E 0) a=(n a:ℤ)-12 at h
    unfold G
    rw [(add_eq_zero_iff_eq _ _).mpr rfl]
    rcases sz with r|r
    · rw [r] at h ⊢
      rw [show D.halfMass (E 0) a=1 by omega]; decide
    · rw [r] at h ⊢
      rw [show D.halfMass (E 0) a=0 by omega]; decide
  have local0 (a:Word 2) (x:Word 6) (ne:x≠o) :
      (if x∈pointsA then 1 else if x∈pointsE then 3 else 0)*((G a x).val:ℤ)≤L a x := by
    have xr:x+o≠0:=fun e=>ne ((add_eq_zero_iff_eq _ _).mp e)
    have hx:=masses x
    have p: (if x∈pointsA then 1 else if x∈pointsE then 3 else 0)=twoFour (v x):=by
      by_cases a:x∈pointsA
      · simp [a,v,twoFour]
      · by_cases b:x∈pointsE <;> simp [a,b,v,twoFour]
    have h:=(even_base (M:=M) hd ev (x+o) xr (by rw [add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,add_zero]; omega) a).1
    rw [p]
    simpa only [M,add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,add_zero,G,L] using h
  have form (a:Word 2) (ne:a≠0):∃ c:Word 4,∀ x,G a x=poly c x := by
    have d : degreeLE 2 (fun x=>((D.halfMass (E x) a:ℤ):F)) :=
      degree_precomp (G:=Word 6) (H:=Word 6) 2 E.toLinearMap.toAddMonoidHom
        (fun y:Word 6=>((D.halfMass y a:ℤ):F)) (D.halfMass_degree ev a ne)
    apply vanishing _ (shift_degree _ d o)
    intro x v0
    have nx:x≠o:=fun h=>by rw [h,oo] at v0; omega
    have nz:E (x+o)≠0:=E.map_ne_zero_iff.mpr (fun e=>nx ((add_eq_zero_iff_eq _ _).mp e))
    have l:=D.half_bounds hd ev _ nz a
    rw [shape x nx,v0] at l
    change ((D.halfMass (E (x+o)) a:ℤ):F)=0
    rw [le_antisymm l.2 l.1,Int.cast_zero]
  have floor (a:Word 2) (ne:a≠0) (sz:n a=16 ∨ n a=12) (c:Word 4) (eq:∀ x,G a x=poly c x) :
      base c≤(if n a=16 then 28 else 36) := by
    let f:=fun x:Word 6=>(if x∈pointsA then 1 else if x∈pointsE then 3 else 0)*((poly c x).val:ℤ)
    have bound:=Finset.sum_le_sum (s:=Finset.univ.erase o) (fun x mx=>show f x≤L a x from by
      have h:=local0 a x (Finset.mem_erase.mp mx).1
      rwa [eq] at h)
    have cut:=Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ o)
    have eq':(∑ x:Word 6,f x)=base c:=by
      have he (x:Word 6):f x=(if x∈pointsA then ((poly c x).val:ℤ) else 0)+
          (if x∈pointsE then 3*((poly c x).val:ℤ) else 0):=by
        unfold f
        have d : x∈pointsA→x∉pointsE:=fun ha hb=>Finset.disjoint_left.mp points.2.2 ha hb
        by_cases h:x∈pointsA
        · simp only [if_pos h,if_neg (d h),one_mul,add_zero]
        · by_cases j:x∈pointsE
          · simp only [if_neg h,if_pos j,zero_add]
          · simp only [if_neg h,if_neg j,zero_mul,add_zero]
      simp only [he,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
        ←Finset.mul_sum,base]
    rw [eq'] at cut
    change (∑ x∈Finset.univ.erase o,f x)≤_ at bound
    have atO:f o=((G a o).val:ℤ):=by unfold f; rw [if_pos mo,one_mul,eq]
    rw [atO,origin a ne sz] at cut
    rw [budgets a ne sz] at bound
    rcases sz with r|r <;> rw [r] at bound cut ⊢ <;> norm_num [show ((1:F).val:ℤ)=1 by decide,show ((0:F).val:ℤ)=0 by decide] at bound cut ⊢ <;> omega
   
  have fs:List.Perm [n r01,n r10,n r11] [16,16,12]:=
    (D.large_frequency hk hd ev hf hi br hr empty (by omega)).2.2.1 m
  have mem (N:ℕ) (mx:N∈[n r01,n r10,n r11]):N=16 ∨ N=12:=by simpa using fs.mem_iff.mp mx
  have ar:=mem (n r01) (by simp); have br':=mem (n r10) (by simp); have cr:=mem (n r11) (by simp)
  have sum:=fs.sum_eq
  change n r01+(n r10+(n r11+0))=16+(16+(12+0)) at sum
  obtain ⟨a,b,c,sa,sb,sc,rot⟩ : ∃ a b c:Word 2,n a=16 ∧ n b=16 ∧ n c=12 ∧
      ((a=r01 ∧ b=r10 ∧ c=r11) ∨ (a=r10 ∧ b=r11 ∧ c=r01) ∨ (a=r11 ∧ b=r01 ∧ c=r10)) := by
    rcases (show (n r01=16 ∧ n r10=16 ∧ n r11=12) ∨ (n r10=16 ∧ n r11=16 ∧ n r01=12) ∨
        (n r11=16 ∧ n r01=16 ∧ n r10=12) by omega) with p|p|p
    · exact ⟨r01,r10,r11,p.1,p.2.1,p.2.2,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨r10,r11,r01,p.1,p.2.1,p.2.2,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    · exact ⟨r11,r01,r10,p.1,p.2.1,p.2.2,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
  have ne:a≠0 ∧ b≠0 ∧ c≠0:=by rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  obtain ⟨A,pA⟩:=form a ne.1
  obtain ⟨B,pB⟩:=form b ne.2.1
  obtain ⟨C0,pC⟩:=form c ne.2.2
  have together (x:Word 6):poly (A+B) x=poly C0 x:=by
    have h:=three_bits M (x+o)
    change G r01 x+G r10 x+G r11 x=0 at h
    have e:G a x+G b x+G c x=0:=by
      rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact h
      · linear_combination h
      · linear_combination h
    rw [pA,pB,pC] at e
    rw [poly_add]
    exact (by decide : ∀ x y:F,x+y=0→x=y) _ _ e
  have a1:poly A o=1:=by rw [←pA,origin a ne.1 (Or.inl sa),sa,if_pos rfl]
  have b1:poly B o=1:=by rw [←pB,origin b ne.2.1 (Or.inl sb),sb,if_pos rfl]
  have p0:0<(pointsA.filter (fun x=>poly A x=1 ∧ poly B x=1)).card:=
    Finset.card_pos.mpr ⟨o,Finset.mem_filter.mpr ⟨mo,a1,b1⟩⟩
  have fa:=floor a ne.1 (Or.inl sa) A pA
  have fb:=floor b ne.2.1 (Or.inl sb) B pB
  have fc:=floor c ne.2.2 (Or.inr sc) C0 pC
  rw [sa,if_pos rfl] at fa
  rw [sb,if_pos rfl] at fb
  rw [sc,if_neg (by decide : (12:ℕ)≠16)] at fc
  have fcc:base (A+B)≤36:=by simp only [base,together]; exact fc
  have th:=local_table A B fa fb fcc p0
  let g (x:Word 6):ℤ := (if x∈pointsA ∧ active A B x then 2 else 0)+
      (if x∈pointsE then (if active A B x then 6 else 8) else 0)
  have loc (x:Word 6) (nx:x≠o):g x≤L a x+L b x+L c x:=by
    have e1:=local0 a x nx
    have e2:=local0 b x nx
    have e3:=local0 c x nx
    have bits:poly A x+poly B x=poly C0 x:=(poly_add A B x).symm.trans (together x)
    by_cases me:x∈pointsE
    · have ma:x∉pointsA:=fun h=>Finset.disjoint_left.mp points.2.2 h me
      have ve:v x=4:=by simp only [v,if_neg ma,if_pos me]
      have nx0:E (x+o)≠0:=E.map_ne_zero_iff.mpr (fun h=>nx ((add_eq_zero_iff_eq _ _).mp h))
      have cap:=D.cap_mass_four hk hd ev hf hi br hr empty (E (x+o)) nx0 ((shape x nx).trans ve)
      have h:=D.capped_joint_loss hd ev nx0 ((shape x nx).trans ve) cap
      have h1:6≤L a x+L b x+L c x:=by
        change 6≤L r01 x+L r10 x+L r11 x at h
        rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
      by_cases b0:active A B x
      · simpa only [g,ma,me,b0,and_false,false_and,ite_false,ite_true,zero_add] using h1
      · have pA':poly A x=0:=(Binary60.Low.bitCases _).resolve_right (fun h=>b0 (Or.inl h))
        have pB':poly B x=0:=(Binary60.Low.bitCases _).resolve_right (fun h=>b0 (Or.inr h))
        rw [pA',pB',zero_add] at bits
        have p : ∀ u:Word 2,u≠0→G u x=0:=by
          intro u nu
          have r:u=a ∨ u=b ∨ u=c:=by
            rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> (revert nu u; decide)
          rcases r with rfl|rfl|rfl
          · exact (pA x).trans pA'
          · exact (pB x).trans pB'
          · exact (pC x).trans bits.symm
        have xr:x+o≠0:=fun e=>nx ((add_eq_zero_iff_eq _ _).mp e)
        have ee:(x+o)+o=x:=by rw [add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,add_zero]
        have h8:=high_extra (M:=M) hd ev (x+o) xr (by rw [ee]; exact ve) cap p
        change 8≤L r01 x+L r10 x+L r11 x at h8
        simp only [g,ma,me,b0,and_false,false_and,ite_false,ite_true,zero_add]
        rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
    · simp only [g,me,ite_false,add_zero]
      by_cases aa:x∈pointsA
      · simp only [pA,pB,pC,if_pos aa,one_mul] at e1 e2 e3
        have hl:= (by decide : ∀ a b c:F,a+b=c→(if a=1 ∨ b=1 then (2:ℤ) else 0)≤
          (a.val:ℤ)+b.val+c.val) _ _ _ bits
        simp only [aa,true_and,active]
        omega
      · simp only [aa,me,ite_false,zero_mul] at e1 e2 e3
        simp only [aa,false_and,ite_false]
        omega
  have aB:=budgets a ne.1 (Or.inl sa); rw [sa,if_pos rfl] at aB
  have bB:=budgets b ne.2.1 (Or.inl sb); rw [sb,if_pos rfl] at bB
  have cB:=budgets c ne.2.2 (Or.inr sc); rw [sc,if_neg (by decide : (12:ℕ)≠16)] at cB
  have bound:=Finset.sum_le_sum (s:=Finset.univ.erase o) (fun x mx=>loc x (Finset.mem_erase.mp mx).1)
  simp only [Finset.sum_add_distrib,aB,bB,cB] at bound
  have g0:g o=2:=by
    have em:o∉pointsE:=fun me=>Finset.disjoint_left.mp points.2.2 mo me
    simp [g,mo,em,active,a1]
  have eqg : (∑ x:Word 6,g x)=
      2*(((pointsA.filter (active A B)).card):ℤ)+80-2*(((pointsE.filter (active A B)).card):ℤ) := by
    have eq (x:Word 6): (if x∈pointsE then (if active A B x then (6:ℤ) else 8) else 0)=
        (if x∈pointsE then 8 else 0)-(if x∈pointsE ∧ active A B x then 2 else 0):=by
      by_cases e:x∈pointsE <;> by_cases a:active A B x <;> simp [e,a]
    simp only [g,eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_filter,
      Finset.filter_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul,points.2.1]
    have eqF (S:Finset (Word 6)) : Finset.univ.filter (fun x=>x∈S ∧ active A B x)=S.filter (active A B) := by
      ext x
      simp
    rw [eqF pointsA,eqF pointsE]
    ring
  have all:=Finset.sum_erase_add (s:=Finset.univ) g (Finset.mem_univ o)
  rw [g0,eqg] at all
  omega
end Binary57.LocalPrices.ThirteenTranslated
