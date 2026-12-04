import Binary57.SevenFourCheck
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem free_three_pairs (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=7)
    (J:Word 6≃ₗ[F] Word 6) (p:Equiv.Perm (Fin 7)) (law:∀ x,perm p (D.siteEval m (J x))=code 4 x)
    (zero:D.quotientPair (J (blockSum checkAxis4)) (J (blockSum freeAxis4))=0) :
    let u:=J (blockSum freeAxis4)
    let v:=J (blockSum checkAxis4)
    ∃ e:Equiv.Perm (Fin 3),
    let z:=fun i:Fin 3=>D.markedAt m (p (freeCol4 (e i)))
    z 0+z 1=v ∧ D.quotientPair (z 0) (z 2)=1 ∧
    (∀ i:Fin 3,D.quotientPair (z i) u=1 ∧ D.quotientPair (z i) v=0) := by
  dsimp only
  let u:=J (blockSum freeAxis4)
  let v:=J (blockSum checkAxis4)
  let y (i:Fin 3):=D.markedAt m (p (freeCol4 i))
  have sym (x y:Word 6):D.quotientPair x y=D.quotientPair y x:=dot_comm _ _
  have alt (x:Word 6):D.quotientPair x x=0:=Symplectic.alternating ev (D.word x 0)
  obtain ⟨eq,_⟩:=block_dots D J m hr p law
  have c0 (i:Fin 3):D.quotientPair (y i) u=1 ∧ D.quotientPair (y i) v=0:=by
    change D.quotientPair (y i) (J (blockSum freeAxis4))=1 ∧
      D.quotientPair (y i) (J (blockSum checkAxis4))=0
    simp only [y,eq]
    exact (by decide : ∀ i:Fin 3,code 4 (blockSum freeAxis4) (freeCol4 i)=1 ∧
      code 4 (blockSum checkAxis4) (freeCol4 i)=0) i
  let k (i:Fin 3):F:=D.quotientPair v (J (blockAxis freeAxis4 i))
  have V:v=combinePoints y k:=
    dual_block D J m hr p law v (Or.inr ⟨rfl,rfl⟩)
      (block_sum_rad D hk hd ev br m p law checkAxis4 (Or.inl rfl)).2
  have nz:k≠0:=by
    intro h
    have s:v=0:=by rw [V,h,map_zero]
    exact J.map_ne_zero_iff.mpr (by decide : blockSum checkAxis4≠0) s
  have even:(∑ j:Fin 3,k j)=0:=by
    change D.quotientPair v u=0 at zero
    have h:=zero
    conv_lhs at h => rw [V,combine_eq]
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      fun j=>(c0 j).1,mul_one] using h
  have s:(k=unit 3 0+unit 3 1) ∨ (k=unit 3 0+unit 3 2) ∨ (k=unit 3 1+unit 3 2):=
    (by decide : ∀ k:Word 3,k≠0→(∑ j:Fin 3,k j)=0→
      (k=unit 3 0+unit 3 1) ∨ (k=unit 3 0+unit 3 2) ∨ (k=unit 3 1+unit 3 2)) k nz even
  obtain ⟨r,d⟩:∃ r:Equiv.Perm (Fin 3),k=unit 3 (r 0)+unit 3 (r 1):=by
    rcases s with s|s|s
    · exact ⟨Equiv.refl _,s⟩
    · exact ⟨Equiv.swap 1 2,s⟩
    · exact ⟨Equiv.swap 0 2,s.trans (add_comm _ _)⟩
  let z (i:Fin 3):=y (r i)
  have U (i:Fin 3):combinePoints y (unit 3 i)=y i:=by rw [combine_eq]; simp [unit,Pi.single_apply,ite_smul]
  have s0:z 0+z 1=v:=by dsimp [z]; rw [V,d,map_add,U,U]
  have z1:z 1=z 0+v:=by rw [←s0,←add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,zero_add]
  have all0 (i:Fin 3):D.quotientPair (z i) v=0:=(c0 (r i)).2
  have all1 (i:Fin 3):D.quotientPair v (z i)=0:=(sym _ _).trans (all0 i)
  have hh:D.quotientPair (z 0) (z 2)=1:=by
    rcases Binary60.Low.bitCases (D.quotientPair (z 0) (z 2)) with e|e
    · apply False.elim
      have notAll:=marks_not_orthogonal D J m hr p law hf hi (Or.inr ⟨rfl,rfl⟩)
        (blockGram D hk hd ev br m p law checkAxis4 (Or.inl rfl))
      apply notAll; intro i j
      have options (i:Fin 3):z i=z 0 ∨ z i=z 0+v ∨ z i=z 2:=by
        rcases (by decide : ∀ i:Fin 3,i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl z1)
        · exact Or.inr (Or.inr rfl)
      have t (i j:Fin 3):D.quotientPair (z i) (z j)=0:=by
        have h0:=alt (z 0)
        have h2:=alt (z 2)
        have h20:=(sym (z 2) (z 0)).trans e
        rcases options i with g|g|g <;> rcases options j with h|h|h <;>
          rw [g,h] <;> simp only [map_add,LinearMap.add_apply,all0,all1,alt,h0,h2,e,h20,zero_add,add_zero]
      have q:=t (r.symm i) (r.symm j)
      dsimp only [z] at q
      rw [r.apply_symm_apply,r.apply_symm_apply] at q
      exact q
    · exact e
  exact ⟨r,s0,hh,fun i=>c0 (r i)⟩
end Binary57.Chart.SevenEval
