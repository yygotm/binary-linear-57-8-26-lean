import Binary57.SevenFourDual
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def refCheck (i:Fin 4):Word 3:=Fin.lastCases (fun _=>1) (unit 3) i
def iCheck (i:Fin 4):Fin 7:=Fin.lastCases checkLast4 checkCol4 i

theorem check_coords {J:Word 6≃ₗ[F] Word 6} (m:D.nConst=7)
    (hr:Module.finrank F (radical C)=2) (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x) (i:Fin 4):
    D.markedAt m (p (iCheck i))=
      combinePoints (fun j:Fin 3=>D.markedAt m (p (checkCol4 j))) (refCheck i) := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change D.markedAt m (p checkLast4)=combinePoints _ (fun _=>1)
    rw [block_marks_relation D m hr p law,combine_eq]; simp
  · simp only [iCheck,refCheck,Fin.lastCases_castSucc]
    rw [combine_eq]; simp [unit,Pi.single_apply,ite_smul]

def gr3 (a b c:F) (i j:Fin 3):F:=
   if i=j then 0 else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then a
   else if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then b else c

private theorem even_radical_three :
    ∀ a b c:F,a+b+c=0→ (a≠0 ∨ b≠0 ∨ c≠0) → ∀ z:Word 3,z≠0→
      (∀ i:Fin 3,∑ j:Fin 3,z j*gr3 a b c j i=0)→
      ∃ e:Equiv.Perm (Fin 4),refCheck (e 0)+refCheck (e 1)=z ∧ refCheck (e 2)+refCheck (e 3)=z := by
   
  have th : ∀ a b c:F,a+b+c=0→ (a≠0 ∨ b≠0 ∨ c≠0) → ∀ z:Word 3,z≠0→
      (∀ i:Fin 3,∑ j:Fin 3,z j*gr3 a b c j i=0)→
      (z=refCheck 0+refCheck 1 ∨ z=refCheck 0+refCheck 2 ∨ z=refCheck 0+refCheck 3) := by decide +kernel
  intro a b c e n z nz q
  rcases th a b c e n z nz q with X|X|X
  · refine ⟨Equiv.refl _,?_,?_⟩ <;> rw [X] <;> decide
  · refine ⟨Equiv.swap 1 2,?_,?_⟩ <;> rw [X] <;> decide
  · refine ⟨Equiv.swap 1 3,?_,?_⟩ <;> rw [X] <;> decide

theorem check_four_pairs (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=7)
    (empty:nonsing C=∅) (J:Word 6≃ₗ[F] Word 6) (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x) :
    let u:=J (blockSum freeAxis4)
    let v:=J (blockSum checkAxis4)
    ∃ e:Equiv.Perm (Fin 4),
    let z:=fun i:Fin 4=>D.markedAt m (p (iCheck (e i)))
    z 0+z 1=u ∧ z 2+z 3=u ∧ D.quotientPair (z 0) (z 2)=1 ∧
    (∀ i:Fin 4,D.quotientPair (z i) v=1 ∧ D.quotientPair (z i) u=0) := by
  dsimp only
  let u:=J (blockSum freeAxis4)
  let v:=J (blockSum checkAxis4)
  let z (i:Fin 4):=D.markedAt m (p (iCheck i))
  let y (i:Fin 3):=D.markedAt m (p (checkCol4 i))
  let a:=D.quotientPair (y 0) (y 1)
  let b:=D.quotientPair (y 0) (y 2)
  let c:=D.quotientPair (y 1) (y 2)
  obtain ⟨eq,det⟩:=block_dots D J m hr p law
  have alt (x:Word 6):D.quotientPair x x=0:=Symplectic.alternating ev (D.word x 0)
  have sym (x y:Word 6):D.quotientPair x y=D.quotientPair y x:=dot_comm _ _
  have G (i j:Fin 3):D.quotientPair (y i) (y j)=gr3 a b c i j:=by
    fin_cases i <;> fin_cases j
    · exact alt (y 0)
    · exact Eq.refl a
    · exact Eq.refl b
    · exact sym (y 1) (y 0)
    · exact alt (y 1)
    · exact Eq.refl c
    · exact sym (y 2) (y 0)
    · exact sym (y 2) (y 1)
    · exact alt (y 2)

  have qy (i:Fin 3):D.qBase (y i)=0:=D.markedAt_q m hk ev (by omega) hr empty _
  have m3:z 3=y 0+y 1+y 2:=by
    change D.markedAt m (p checkLast4)=_
    have h:=block_marks_relation D m hr p law
    rw [Fin.sum_univ_three] at h
    exact h
  have par:a+b+c=0:=by
    have qt:D.qBase (y 0+y 1)=a:=by rw [D.base_add_symm ev,qy,qy,zero_add,zero_add]
    have bt:D.quotientPair (y 0+y 1) (y 2)=b+c:=by rw [map_add,LinearMap.add_apply]
    have q3:D.qBase (z 3)=0:=D.markedAt_q m hk ev (by omega) hr empty _
    rw [m3,D.base_add_symm ev,qt,qy,add_zero,bt,←add_assoc] at q3
    exact q3
  have notall := marks_not_orthogonal D J m hr p law hf hi
    (Or.inl ⟨rfl,rfl⟩) (blockGram D hk hd ev br m p law freeAxis4 (Or.inr rfl))
  have non:a≠0 ∨ b≠0 ∨ c≠0:=by
    by_contra! t; apply notall
    intro i j; change D.quotientPair (y i) (y j)=0
    rw [G,t.1,t.2.1,t.2.2]; exact (by decide : ∀ i j:Fin 3,gr3 0 0 0 i j=0) _ _
  have c0:∀ i:Fin 4,D.quotientPair (z i) v=1 ∧ D.quotientPair (z i) u=0:=by
    intro i
    change D.quotientPair (z i) (J (blockSum checkAxis4))=1 ∧ D.quotientPair (z i) (J (blockSum freeAxis4))=0
    simp only [z,eq]
    exact (by decide +kernel : ∀ i:Fin 4,code 4 (blockSum checkAxis4) (iCheck i)=1 ∧
      code 4 (blockSum freeAxis4) (iCheck i)=0) i
  let k (i:Fin 3):F:=D.quotientPair u (J (blockAxis checkAxis4 i))
  have U:u=combinePoints y k:=
    dual_block D J m hr p law u (Or.inl ⟨rfl,rfl⟩)
      (block_sum_rad D hk hd ev br m p law freeAxis4 (Or.inr rfl)).2
  have nz:k≠0:=by
    intro h
    have s : u=0:=by rw [U,h,map_zero]
    exact J.map_ne_zero_iff.mpr (by decide : blockSum freeAxis4≠0) s
  have kernel (i:Fin 3):(∑ j:Fin 3,k j*gr3 a b c j i)=0:=by
    have t:D.quotientPair (y i) u=0:=by
      simpa only [z,y,iCheck,Fin.lastCases_castSucc] using (c0 i.castSucc).2
    have e:D.quotientPair u (y i)=0:=(sym _ _).trans t
    conv_lhs at e => rw [U,combine_eq]
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,G] using e
  obtain ⟨r,s,t⟩:=even_radical_three a b c par non k nz kernel
  have F (i:Fin 4):z i=combinePoints y (refCheck i):=check_coords D m hr p law i
  have d0:z (r 0)+z (r 1)=u:=by rw [F,F,←map_add,s,←U]
  have d1:z (r 2)+z (r 3)=u:=by rw [F,F,←map_add,t,←U]
  let L:=fun i:Fin 4=>z (r i)
  have l1:L 1=L 0+u:=by
    change L 0+L 1=u at d0
    rw [←d0,←add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,zero_add]
  have l3:L 3=L 2+u:=by
    change L 2+L 3=u at d1
    rw [←d1,←add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,zero_add]
  have h: D.quotientPair (L 0) (L 2)=1:=by
    rcases Binary60.Low.bitCases (D.quotientPair (L 0) (L 2)) with h|h
    · have o (i:Fin 4):D.quotientPair (L i) u=0:=(c0 _).2
      have t (i:Fin 4):D.quotientPair u (L i)=0:=(sym _ _).trans (o i)
      have options (i:Fin 4):L i=L 0 ∨ L i=L 0+u ∨ L i=L 2 ∨ L i=L 2+u:=by
        rcases (by decide : ∀ i:Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl l1)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr l3))
      have B (i j:Fin 4):D.quotientPair (L i) (L j)=0:=by
        have h0:=alt (L 0)
        have h2:=alt (L 2)
        have h20:= (sym (L 2) (L 0)).trans h
        rcases options i with w|w|w|w <;> rcases options j with v|v|v|v <;>
          rw [w,v] <;> simp only [map_add,LinearMap.add_apply,o,t,alt,h0,h2,h,h20,zero_add,add_zero]
      exfalso
      have A (i j:Fin 3):D.quotientPair (y i) (y j)=0:=by
        have gg:=B (r.symm i.castSucc) (r.symm j.castSucc)
        dsimp only [L] at gg
        rw [r.apply_symm_apply,r.apply_symm_apply] at gg
        simpa only [z,y,iCheck,Fin.lastCases_castSucc] using gg
      exact notall A

    · exact h
  exact ⟨r,d0,d1,h,fun i=>c0 (r i)⟩
end Binary57.Chart.SevenEval
