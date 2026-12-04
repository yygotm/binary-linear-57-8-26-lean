import Binary57.SevenFourPair
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
variable {C:BinaryCode 57} (D:Chart C 6 2)

private theorem unit_apply_comb {n:ℕ} (a:Fin n→Word 6) (j:Fin n):
    combinePoints a (unit n j)=a j:=by
  rw [combine_eq]; simp [unit,Pi.single_apply,ite_smul]

theorem dual_coords_model (J:Word 6≃ₗ[F] Word 6) (m:D.nConst=7)
    (hr:Module.finrank F (radical C)=2) (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x)
    (z:Word 6):
    z=combinePoints (fun j:Fin 6=>D.markedAt m (p j.castSucc))
      (fun j=>D.quotientPair z (J (unit 6 j))) := by
  obtain ⟨f,det⟩:=block_dots D J m hr p law
  apply det
  intro j
  rw [D.eval_combine]
  change D.quotientPair z (J (unit 6 j))=
    dot (fun k=>D.quotientPair z (J (unit 6 k)))
      (fun i:Fin 6=>D.quotientPair (D.markedAt m (p i.castSucc)) (J (unit 6 j)))
  simp only [f,code_front]
  exact (by decide +kernel : ∀ x:Word 6,∀ i:Fin 6,x i=dot x (unit 6 i)) (fun k=>D.quotientPair z (J (unit 6 k))) j

theorem dual_block (J:Word 6≃ₗ[F] Word 6) (m:D.nConst=7)
    (hr:Module.finrank F (radical C)=2) (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x)
    (z:Word 6) {f g:Fin 3→Fin 6}
    (s:(f=checkAxis4 ∧ g=freeAxis4) ∨ (f=freeAxis4 ∧ g=checkAxis4))
    (L:∀ i:Fin 3,D.quotientPair z (J (blockAxis g i))=0) :
    z=combinePoints (fun i:Fin 3=>D.markedAt m (p (f i).castSucc))
      (fun i=>D.quotientPair z (J (blockAxis f i))) := by
  let W := combinePoints (fun j:Fin 6=>D.markedAt m (p j.castSucc))
  let c : Word 6:=fun j=>D.quotientPair z (J (unit 6 j))
  have l:c=∑ i:Fin 3,c (f i) • blockAxis f i:=in_block s c L
  have h:=dual_coords_model D J m hr p law z
  change z=W c at h
  rw [l,map_sum] at h
  simp only [map_smul] at h
  have v (i:Fin 3):W (blockAxis f i)=D.markedAt m (p (f i).castSucc):=unit_apply_comb _ _
  simp only [v] at h
  exact h.trans (combine_eq _ _).symm

theorem marks_not_orthogonal (J:Word 6≃ₗ[F] Word 6) (m:D.nConst=7)
    (hr:Module.finrank F (radical C)=2) (p:Equiv.Perm (Fin 7))
    (law:∀ x,perm p (D.siteEval m (J x))=code 4 x)
    (hf:full C) (hi:Function.Injective (column C))
    {f g:Fin 3→Fin 6} (s:(f=checkAxis4 ∧ g=freeAxis4) ∨ (f=freeAxis4 ∧ g=checkAxis4))
    (gram:∀ i j:Fin 3,D.quotientPair (J (blockAxis g i)) (J (blockAxis g j))=if i=j then 0 else 1) :
    ¬∀ i j:Fin 3,D.quotientPair (D.markedAt m (p (f i).castSucc)) (D.markedAt m (p (f j).castSucc))=0 := by
  intro all
  obtain ⟨eq,_⟩:=block_dots D J m hr p law
  let z (i:Fin 3):=D.markedAt m (p (f i).castSucc)
  have swapped:(g=checkAxis4 ∧ f=freeAxis4) ∨ (g=freeAxis4 ∧ f=checkAxis4):=s.elim
    (fun h=>Or.inr h.symm) (fun h=>Or.inl h.symm)
  have eq0 (i j:Fin 3):D.quotientPair (z i) (J (blockAxis g j))=0:=by
    change D.quotientPair (D.markedAt m (p (f i).castSucc)) (J (blockAxis g j))=0
    rw [eq,code_front]
    have z (i j:Fin 3):blockAxis g j (f i)=0:=by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (by decide : ∀ x y:Fin 3,blockAxis freeAxis4 y (checkAxis4 x)=0) i j
      · exact (by decide : ∀ x y:Fin 3,blockAxis checkAxis4 y (freeAxis4 x)=0) i j
    exact z i j
  have nz (i:Fin 3):z i≠0:=D.markedAt_ne m hf hr _
  have r (i:Fin 3):z i=J (blockSum g):=
    (block_dual_rad D m hr p law swapped gram (z i) (fun j=>all j i) (eq0 i)).resolve_left (nz i)
  have d:=D.markedAt_inj m hi hr ((r 0).trans (r 1).symm)
  have e:=Fin.castSucc_injective _ (p.injective d)
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (by decide : checkAxis4 0≠checkAxis4 1) e
  · exact (by decide : freeAxis4 0≠freeAxis4 1) e
end Binary57.Chart.SevenEval
