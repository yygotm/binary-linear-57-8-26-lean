import Binary57.NineOneAffineOmega
namespace Binary57.Chart.OneProjection.AffineOmega
open Binary58 BinaryBasics CodeArithmetic Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem degree_aff (A:Aff) {k:ℕ} {f:Word 4→F} (hf:degreeLE k f) :
    degreeLE k (f ∘ A.eval) :=
  degree_precomp k A.linear.toLinearMap.toAddMonoidHom _
    (Binary60.Low.translateDeg k A.shift hf)

theorem bit_affine (u:Word 4) : degreeLE 1 (fun x:Word 4=>insideBit u x 1) := by
  let L:Word 4→ₗ[F] F := Binary60.dotLin ![u 1,u 0,u 3,u 2]
  have e (x:Word 4):insideBit u x 1=L x+hyp4 u:=by
    simp only [insideBit,wPair,hyp4,Pi.add_apply,one_mul,L,Binary60.dotLin,dot,Fin.sum_univ_four]
    change _ = x 0*u 1+x 1*u 0+x 2*u 3+x 3*u 2+(u 0*u 1+u 2*u 3)
    have a:=CharTwo.add_self_eq_zero (x 0*x 1)
    have b:=CharTwo.add_self_eq_zero (x 2*x 3)
    have c:=CharTwo.add_self_eq_zero (u 0*u 1)
    have d:=CharTwo.add_self_eq_zero (u 2*u 3)
    linear_combination a+b+c+d
  intro a b x
  simp only [diff,e,map_add]
  ring

theorem relabel_three (a b c:Fin 6) (ab:a≠b) (ac:a≠c) (bc:b≠c):
    ∃ p:Equiv.Perm (Fin 6),p 0=a ∧ p 1=b ∧ p 2=c := by
  let f (i:Fin 3):Fin 6:=i.castLE (by decide)
  let g (i:Fin 3):Fin 6:=![a,b,c] i
  have fi:Function.Injective f:=fun x y h=>Fin.ext (congrArg (fun z:Fin 6=>z.val) h)
  have gi:Function.Injective g:=by
    intro x y e
    fin_cases x <;> fin_cases y <;> first
    | rfl
    | exact (ab e).elim
    | exact (ab e.symm).elim
    | exact (ac e).elim
    | exact (ac e.symm).elim
    | exact (bc e).elim
    | exact (bc e.symm).elim
  obtain ⟨p,eq⟩:=Equiv.Perm.exists_extending_pair f g fi gi
  exact ⟨p,eq 0,eq 1,eq 2⟩

theorem relabel_four (a b c d:Fin 6) (ab:a≠b) (ac:a≠c) (ad:a≠d)
    (bc:b≠c) (bd:b≠d) (cd:c≠d):
    ∃ p:Equiv.Perm (Fin 6),p 0=a ∧ p 1=b ∧ p 2=c ∧ p 3=d := by
  let f (i:Fin 4):Fin 6:=i.castLE (by decide)
  let g (i:Fin 4):Fin 6:=![a,b,c,d] i
  have fi:Function.Injective f:=fun x y h=>Fin.ext (congrArg (fun z:Fin 6=>z.val) h)
  have gi:Function.Injective g:=by
    intro x y e
    fin_cases x <;> fin_cases y <;> first
    | rfl
    | exact (ab e).elim
    | exact (ab e.symm).elim
    | exact (ac e).elim
    | exact (ac e.symm).elim
    | exact (ad e).elim
    | exact (ad e.symm).elim
    | exact (bc e).elim
    | exact (bc e.symm).elim
    | exact (bd e).elim
    | exact (bd e.symm).elim
    | exact (cd e).elim
    | exact (cd e.symm).elim
  obtain ⟨p,eq⟩:=Equiv.Perm.exists_extending_pair f g fi gi
  exact ⟨p,eq 0,eq 1,eq 2,eq 3⟩

theorem pair_labels (u v:Word 4) (u0:u≠0) (v0:v≠0) (ne:u≠v) :
    ∃ (t:Fin 2) (p:Equiv.Perm (Fin 6)),
      u=omegaPoint (p 0)+omegaPoint (p 1) ∧
      v=if t=0 then omegaPoint (p 0)+omegaPoint (p 2)
        else omegaPoint (p 2)+omegaPoint (p 3) := by
  obtain ⟨a,b,ab,rfl⟩:=pair_unique u u0
  obtain ⟨c,d,cd,rfl⟩:=pair_unique v v0
  have same (k i j:Fin 6) (ki:k≠i) (kj:k≠j) (ij:i≠j):
      ∃ p:Equiv.Perm (Fin 6),omegaPoint k+omegaPoint i=omegaPoint (p 0)+omegaPoint (p 1) ∧
        omegaPoint k+omegaPoint j=omegaPoint (p 0)+omegaPoint (p 2) := by
    obtain ⟨p,r,s,t⟩:=relabel_three k i j ki kj ij
    exact ⟨p,by rw [r,s],by rw [r,t]⟩
  by_cases ac:a=c
  · subst c
    have bd:b≠d:=fun k=>ne (by rw [k])
    obtain ⟨p,x,y⟩:=same a b d ab.ne cd.ne bd
    exact ⟨0,p,x,y⟩
  by_cases ad:a=d
  · subst d
    have bc:b≠c:=fun k=>ne (by rw [k,add_comm])
    obtain ⟨p,x,y⟩:=same a b c ab.ne ac bc
    exact ⟨0,p,x,(add_comm _ _).trans y⟩
  by_cases bc:b=c
  · subst c
    obtain ⟨p,x,y⟩:=same b a d ab.ne.symm cd.ne ad
    exact ⟨0,p,(add_comm _ _).trans x,y⟩
  by_cases bd:b=d
  · subst d
    obtain ⟨p,x,y⟩:=same b a c ab.ne.symm cd.ne.symm ac
    exact ⟨0,p,(add_comm _ _).trans x,(add_comm _ _).trans y⟩
  obtain ⟨p,w,x,y,z⟩:=relabel_four a b c d ab.ne ac ad bc bd cd.ne
  exact ⟨1,p,by rw [w,x],by rw [if_neg (by decide : (1:Fin 2)≠0),y,z]⟩

theorem normalize (u v:Word 4) (u0:u≠0) (v0:v≠0) (ne:u≠v) :
    ∃ (t:Fin 2) (A:Aff),
      (∀ y,hyp4 (A.eval y)=hyp4 y) ∧
      (∀ y,insideBit u (A.eval y) 1=insideBit (omegaPoint 0+omegaPoint 1) y 1) ∧
      (∀ y,insideBit v (A.eval y) 1=
        insideBit (if t=0 then omegaPoint 0+omegaPoint 2 else omegaPoint 2+omegaPoint 3) y 1) := by
  obtain ⟨t,p,x,y⟩:=pair_labels u v u0 v0 ne
  obtain ⟨A,law⟩:=extend_perm p
  refine ⟨t,A,q_preserved p A law,?_⟩
  have row (i j:Fin 6) (d:i≠j) (z:Word 4)
      (ez:z=omegaPoint (p i)+omegaPoint (p j)):
      ∀ w,insideBit z (A.eval w) 1=insideBit (omegaPoint i+omegaPoint j) w 1:=by
    have f:degreeLE 1 ((fun w=>insideBit z w 1) ∘ A.eval):=degree_aff A (bit_affine z)
    have h:=degree_one_agree f (bit_affine (omegaPoint i+omegaPoint j))
      (fun k=>by
        change insideBit z (A.eval (omegaPoint k)) 1=_
        rw [law,ez,bit_pair _ _ (fun h=>d (p.injective h)),bit_pair _ _ d]
        simp only [p.apply_eq_iff_eq])
    exact congrFun h
  refine ⟨row 0 1 (by decide) u x,?_⟩
  rcases ((by decide : ∀ t:Fin 2,t=0 ∨ t=1) t) with rfl|rfl
  · exact row 0 2 (by decide) v y
  · exact row 2 3 (by decide) v y

end Binary57.Chart.OneProjection.AffineOmega
