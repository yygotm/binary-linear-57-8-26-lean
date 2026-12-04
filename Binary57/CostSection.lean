import Binary57.CostResidual
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem outside_parameters {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (unbalanced : delta C≠128) (c : C) (heavy : wt c.val=48 ∨ wt c.val=46) :
    let E := (outsideL c).range
    Module.finrank F E=7 ∧ Module.finrank F (((outside c.val) → F) ⧸ E)=50-wt c.val ∧
    (∀ x∈E,x≠0 → (52-wt c.val)/2≤hammingNorm x) ∧ (∃ x∈E,(hammingNorm x:F)=1) := by
  have cn : c≠0 := by rintro rfl; simp [wt] at heavy
  have small : wt c.val<2*26 := by omega
  have kernel : (outsideL c).ker=(puncture c.val C).ker := by
    ext x; simp only [LinearMap.mem_ker,←hammingNorm_eq_zero,outside_wt,wt]
  have r1 := (outsideL c).finrank_range_add_finrank_ker
  have r2 := (puncture c.val C).finrank_range_add_finrank_ker
  have res := residual_dimension hd c cn small
  have dim : Module.finrank F (outsideL c).range=7 := by
    rw [kernel] at r1; change Module.finrank F C=8 at hk; omega
  have quotient := Submodule.finrank_quotient_add_finrank (outsideL c).range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at quotient
  have off := outside_card c.val
  change _+wt c.val=57 at off
  refine ⟨dim,by omega,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ nz
    have norm := residual_distance hd c
    have non : puncture c.val C x≠0 := by
      intro e; apply nz; apply hammingNorm_eq_zero.mp; rw [outside_wt,e]; rfl
    have lo := norm _ ⟨x,rfl⟩ non; rw [outside_wt]
    change 26-wt c.val/2≤wt (puncture c.val C x) at lo; omega
  · have nr : c∉radical C := by
      rcases heavy with w|w
      · exact (heavy48_restrictions hk hd ev hf hi c w).1
      · exact heavy46_nonradical hk ev unbalanced c w
    obtain ⟨x,h⟩ := outside_odd ev nr; exact ⟨_,⟨x,rfl⟩,h⟩

theorem lift_residual {C : BinaryCode 57} {c : C} (φ : Word 7 ≃ₗ[F] (outsideL c).range) :
    ∃ L : Word 7 →ₗ[F] C,∀ x,outsideL c (L x)=(φ x).val := by
  let p := (outsideL c).rangeRestrict
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fun ⟨_,x,h⟩ => ⟨x,Subtype.ext h⟩))
  refine ⟨s.comp φ.toLinearMap,fun x => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hs (φ x))

 

theorem normalize_section {C : BinaryCode 57} (ev : ∀ x : C,2∣wt x.val) (c : C)
    (L : (Word 6×F) →ₗ[F] C) (par : ∀ z y,dot (L (z,y)).val c.val=y)
    (n : wt c.val=48 ∨ wt c.val=46) :
    ∃ K : (Word 6×F) →ₗ[F] C,∃ Q : Word 6 → F,degreeLE 2 Q ∧
      (wt c.val=48 → Q 0=0) ∧ (∀ x,outsideL c (K x)=outsideL c (L x)) ∧
      ∀ z y, halfBit (K (z,y)).val=Q z+(if wt c.val=46 ∧ y=0 then Q 0 else 0) := by
  let lz := (Binary60.dotLin (L (0,1)).val).comp (C.subtype.comp L)
  let coeff : (Word 6×F) →ₗ[F] F := lz + (halfBit (L (0,1)).val) • LinearMap.snd F _ _
  let K := L+coeff.smulRight c
  let t : F := halfBit (L (0,1)).val
  let U := fun z : Word 6 => halfBit (L (z,0)).val
  let V := fun z : Word 6 => dot (L (z,0)).val (L (0,1)).val
  have changeQ (z : Word 6) (y : F) : halfBit (K (z,y)).val=
      halfBit (L (z,y)).val+coeff (z,y)*(halfBit c.val+y) := by
    have off := par z y
    change halfBit (L (z,y)+coeff (z,y) • c).val=_
    rcases (by decide : ∀ a : F,a=0 ∨ a=1) (coeff (z,y)) with e|e
    · simp [e]
    · rw [e,one_smul,one_mul,halfBit_add ev,off,add_assoc]
  have add (z : Word 6) : L (z,1)=L (z,0)+L (0,1) := by rw [←map_add]; simp
  have alt : dot (L (0,1)).val (L (0,1)).val=0 := by
    have h := halfBit_add ev (L (0,1)) (L (0,1))
    have zz : L (0,1)+L (0,1)=0 := Subtype.ext (funext fun i => (by decide : ∀ a : F,a+a=0) _)
    simpa [zz,halfBit,CharTwo.add_self_eq_zero] using h.symm
  have c0 (z) : coeff (z,0)=V z := by simp [coeff,lz,V,Binary60.dotLin]
  have c1 (z) : coeff (z,1)=V z+t := by
    change dot (L (z,1)).val (L (0,1)).val+_ = _
    rw [add,Submodule.coe_add,dot_add_left,alt,add_zero]
    simp [t,V]
  have zero : U 0=0 := by change halfBit (L 0).val=0; simp [halfBit]
  have vzero : V 0=0 := by change dot (L 0).val _=0; simp [dot]
  have dU : degreeLE 2 U := by
    change degreeLE 2 ((fun x : C => halfBit x.val) ∘ (L.comp (LinearMap.inl F (Word 6) F)).toAddMonoidHom)
    exact degree_precomp 2 _ _ (halfWeight_degree C ev)
  have dV : degreeLE 2 V := by
    let P := lz.comp (LinearMap.inl F (Word 6) F)
    change degreeLE 2 (fun x => P x)
    intro a b c x; simp [diff,map_add]
  have extPart (x) : outsideL c (K x)=outsideL c (L x) := by
    have del : outsideL c c=0 := by ext i; exact (Finset.mem_filter.mp i.property).2
    simp [K,LinearMap.smulRight_apply,del]
  have layer (z) : halfBit (L (z,1)).val=U z+t+V z := by rw [add,halfBit_add ev]
  rcases n with w|w
  · refine ⟨K,U,dU,fun _ => zero,extPart,fun z y => ?_⟩
    have q : halfBit c.val=0 := by unfold halfBit; change hammingNorm c.val=48 at w; rw [w]; decide
    rcases (by decide : ∀ b : F,b=0 ∨ b=1) y with rfl|rfl
    · simp [changeQ,q,U,w]
    · rw [changeQ,c1,layer,q]; simp only [w,show ¬48=46 by decide,false_and,ite_false,zero_add,mul_one,add_zero]; exact (by decide : ∀ a b c : F,a+b+c+(c+b)=a) _ _ _
  · let Q := fun z => U z+V z+t
    refine ⟨K,Q,Binary60.Low.addDeg 2 (Binary60.Low.addDeg 2 dU dV) (Binary60.Low.constDeg 2 t),by omega,extPart,fun z y => ?_⟩
    have q : halfBit c.val=1 := by unfold halfBit; change hammingNorm c.val=46 at w; rw [w]; decide
    rcases (by decide : ∀ b : F,b=0 ∨ b=1) y with rfl|rfl
    · rw [changeQ,c0,q]; change U z+V z*(1+0)=_; simp only [Q,w,zero,vzero,zero_add,add_zero,mul_one,and_self,ite_true]; exact (by decide : ∀ a b t : F,a+b=a+b+t+t) _ _ _
    · rw [changeQ,c1,layer,q]; simp [w,Q,CharTwo.add_self_eq_zero,add_comm,add_left_comm]

end Binary57
