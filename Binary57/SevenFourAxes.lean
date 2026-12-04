import Binary57.SevenFourRealize
import Binary57.SevenFourFree
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic PairNormal
open LocalPrices.Seven4 (v)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {C:BinaryCode 57} (D:Chart C 6 2)

structure FourAxes (m:D.nConst=7) where
  a : Word 6
  b : Word 6
  u : Word 6
  d : Word 6
  e : Word 6
  v0 : Word 6
  k : (Fin 4⊕Fin 3)≃Fin 7
  z : ∀ i:Fin 4,D.markedAt m (k (Sum.inl i))=(![a,a+u,b,b+u]:Fin 4→Word 6) i
  y : ∀ i:Fin 3,D.markedAt m (k (Sum.inr i))=(![d,d+v0,e]:Fin 3→Word 6) i
  spans : ∀ x:Word 6,x∈Submodule.span F (Set.range (D.markedAt m))
  q : ∀ i:Fin 6,D.qBase ((![a,b,u,d,e,v0]:Fin 6→Word 6) i)=0
  pab:D.quotientPair a b=1
  pau:D.quotientPair a u=0
  pad:D.quotientPair a d=0
  pae:D.quotientPair a e=0
  pav:D.quotientPair a v0=1
  pbu:D.quotientPair b u=0
  pbe:D.quotientPair b e=0
  pbv:D.quotientPair b v0=1
  pud:D.quotientPair u d=1
  pue:D.quotientPair u e=1
  puv:D.quotientPair u v0=0
  pde:D.quotientPair d e=1
  pdv:D.quotientPair d v0=0
  pev:D.quotientPair e v0=0

private theorem row4 {X:Type*} (f:Fin 4→X) (a b c d:X)
    (h0:f 0=a) (h1:f 1=b) (h2:f 2=c) (h3:f 3=d) (i:Fin 4) :
    f i=(![a,b,c,d]:Fin 4→X) i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem row3 {X:Type*} (f:Fin 3→X) (a b c:X)
    (h0:f 0=a) (h1:f 1=b) (h2:f 2=c) (i:Fin 3) :
    f i=(![a,b,c]:Fin 3→X) i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem row6 {X:Type*} (p:X→Prop) (a b c d e f:X)
    (h0:p a) (h1:p b) (h2:p c) (h3:p d) (h4:p e) (h5:p f) (i:Fin 6) :
    p ((![a,b,c,d,e,f]:Fin 6→X) i) := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem four_axes (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=7) (empty:nonsing C=∅)
    (w:Word 7) (ell:wt w=4) (ran:(D.siteEval m).range=(Binary60.dotLin w).ker) :
    Nonempty (FourAxes D m) := by
  obtain ⟨p,J,law⟩:=site_model D hk hd ev (by omega) m w (by omega) ran
  rw [ell] at law
  let u:=J (blockSum freeAxis4)
  let v0:=J (blockSum checkAxis4)
  obtain ⟨r,cu,du,pair,cu_all⟩:=check_four_pairs D hk hd ev hf hi br hr m empty J p law
  let z (i:Fin 4):=D.markedAt m (p (iCheck (r i)))
  change z 0+z 1=u at cu
  change z 2+z 3=u at du
  change D.quotientPair (z 0) (z 2)=1 at pair
  change ∀ i,D.quotientPair (z i) v0=1 ∧ D.quotientPair (z i) u=0 at cu_all
  have sym (x y:Word 6):D.quotientPair x y=D.quotientPair y x:=dot_comm _ _
  have alt (x:Word 6):D.quotientPair x x=0:=Symplectic.alternating ev (D.word x 0)
  have uv:D.quotientPair v0 u=0:=by
    rw [←cu,map_add]
    simp only [LinearMap.add_apply,sym v0 (z _),(cu_all _).1,CharTwo.add_self_eq_zero]
  obtain ⟨r',cv,bf,cv_all⟩:=free_three_pairs D hk hd ev hf hi br hr m J p law uv
  let y (i:Fin 3):=D.markedAt m (p (freeCol4 (r' i)))
  change y 0+y 1=v0 at cv
  change D.quotientPair (y 0) (y 2)=1 at bf
  change ∀ i,D.quotientPair (y i) u=1 ∧ D.quotientPair (y i) v0=0 at cv_all
  have c1:z 1=z 0+u:=by rw [←cu,←add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,zero_add]
  have c3:z 3=z 2+u:=by rw [←du,←add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,zero_add]
  have d1:y 1=y 0+v0:=by rw [←cv,←add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,zero_add]
  let e:=y 2
  let A:=if D.quotientPair (z 0) e=0 then Equiv.refl (Fin 4) else Equiv.swap 0 1
  let B:=if D.quotientPair (z 2) e=0 then Equiv.refl (Fin 4) else Equiv.swap 2 3
  let R:=A.trans B
  let a:=z (R 0)
  let b:=z (R 2)
  let P:=if D.quotientPair a (y 0)=0 then Equiv.refl (Fin 3) else Equiv.swap 0 1
  let d:=y (P 0)
  have u0 (i:Fin 4):D.quotientPair u (z i)=0:=(sym _ _).trans (cu_all i).2
  have u1 (i:Fin 3):D.quotientPair u (y i)=1:=(sym _ _).trans (cv_all i).1
  have bd0 (i:Fin 3):D.quotientPair v0 (y i)=0:=(sym _ _).trans (cv_all i).2
  have uu:u+u=0:=(add_eq_zero_iff_eq _ _).mpr rfl
  have vv:v0+v0=0:=(add_eq_zero_iff_eq _ _).mpr rfl
  have shifts:
      (a=z 0 ∨ a=z 0+u) ∧ (b=z 2 ∨ b=z 2+u) ∧
      z (R 1)=a+u ∧ z (R 3)=b+u ∧
      D.quotientPair a e=0 ∧ D.quotientPair b e=0 := by
    unfold R A B a b
    rcases Binary60.Low.bitCases (D.quotientPair (z 0) e) with h|h <;>
      rcases Binary60.Low.bitCases (D.quotientPair (z 2) e) with k|k
    all_goals
      simp only [R,A,B,a,b,h,k,zero_ne_one,one_ne_zero,ite_true,ite_false,Equiv.trans_apply,
        show (Equiv.swap (0:Fin 4) 1) 0=1 by decide,
        show (Equiv.swap (0:Fin 4) 1) 1=0 by decide,
        show (Equiv.swap (0:Fin 4) 1) 2=2 by decide,
        show (Equiv.swap (0:Fin 4) 1) 3=3 by decide,
        show (Equiv.swap (2:Fin 4) 3) 0=0 by decide,
        show (Equiv.swap (2:Fin 4) 3) 1=1 by decide,
        show (Equiv.swap (2:Fin 4) 3) 2=3 by decide,
        show (Equiv.swap (2:Fin 4) 3) 3=2 by decide,
        Equiv.refl_apply,c1,c3,map_add,LinearMap.add_apply,
        show D.quotientPair u e=1 from u1 2,CharTwo.add_self_eq_zero,
        add_assoc,uu,add_zero,or_true,true_or,and_true,true_and]
  have shifts' : (d=y 0 ∨ d=y 0+v0) ∧ y (P 1)=d+v0 ∧ y (P 2)=e ∧ D.quotientPair a d=0 := by
    have j:D.quotientPair a v0=1:=(cu_all _).1
    unfold P d
    rcases Binary60.Low.bitCases (D.quotientPair a (y 0)) with h|h
    all_goals
      simp only [P,d,h,zero_ne_one,one_ne_zero,ite_true,ite_false,
        show (Equiv.swap (0:Fin 3) 1) 0=1 by decide,
        show (Equiv.swap (0:Fin 3) 1) 1=0 by decide,
        show (Equiv.swap (0:Fin 3) 1) 2=2 by decide,
        Equiv.refl_apply,d1,map_add,j,CharTwo.add_self_eq_zero,add_assoc,vv,add_zero,e,
        or_true,true_or,and_true,true_and]
  obtain ⟨aa,bb,za,zb,ae,be⟩:=shifts
  obtain ⟨dd,yd,ye,ad⟩:=shifts'
  have ab:D.quotientPair a b=1:=by
    rcases aa with h|h <;> rcases bb with k|k <;> rw [h,k] <;>
      simp only [map_add,LinearMap.add_apply,pair,u0,(cu_all _).2,alt,zero_add,add_zero]
  have de:D.quotientPair d e=1:=by
    rcases dd with h|h <;> rw [h] <;> simp only [e,map_add,LinearMap.add_apply,bf,bd0,add_zero]
  let base : (Fin 4⊕Fin 3)≃Fin 7:=Equiv.ofBijective (Sum.elim iCheck freeCol4) (by decide)
  let perm: (Fin 4⊕Fin 3)≃Fin 7:=(Equiv.sumCongr (R.trans r) (P.trans r')).trans (base.trans p)
  refine ⟨{
    a:=a,b:=b,u:=u,d:=d,e:=e,v0:=v0,k:=perm
    z:=?_, y:=?_, spans:=?_, q:=?_
    pab:=ab
    pau:=(cu_all (R 0)).2
    pad:=ad
    pae:=ae
    pav:=(cu_all (R 0)).1
    pbu:=(cu_all (R 2)).2
    pbe:=be
    pbv:=(cu_all (R 2)).1
    pud:=(sym u d).trans ((cv_all (P 0)).1)
    pue:=u1 2
    puv:=(sym u v0).trans uv
    pde:=de
    pdv:=(cv_all (P 0)).2
    pev:=(cv_all 2).2
  }⟩
  · intro i
    change z (R i)=(![a,a+u,b,b+u]:Fin 4→Word 6) i
    exact row4 (fun i=>z (R i)) a (a+u) b (b+u) rfl za rfl zb i
  · intro i
    change y (P i)=(![d,d+v0,e]:Fin 3→Word 6) i
    exact row3 (fun i=>y (P i)) d (d+v0) e rfl yd ye i
  · intro x
    let K:=Submodule.span F (Set.range (D.markedAt m))
    obtain ⟨j,rfl⟩:=(block_mark_basis D m hr p law).2 x
    rw [combine_eq]
    exact K.sum_mem (fun i _=>K.smul_mem _ (Submodule.subset_span ⟨p i.castSucc,rfl⟩))
  · intro i
    have qz (i:Fin 4):D.qBase (z i)=0:=D.markedAt_q m hk ev (by omega) hr empty _
    have qy (i:Fin 3):D.qBase (y i)=0:=D.markedAt_q m hk ev (by omega) hr empty _
    exact row6 (fun x=>D.qBase x=0) a b u d e v0 (qz (R 0)) (qz (R 2))
      (block_sum_rad D hk hd ev br m p law freeAxis4 (Or.inr rfl)).1
      (qy (P 0)) (qy 2) (block_sum_rad D hk hd ev br m p law checkAxis4 (Or.inl rfl)).1 i

end Binary57.Chart.SevenEval
