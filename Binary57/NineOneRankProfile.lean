import Binary57.NineOneActualProfiles
import Binary57.NineOnePeriodRule
namespace Binary57.NineOneAggregate
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open Chart.OneProjection Chart.OneProjection.AffineOmega
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {C:BinaryCode 57} {D:Chart C 6 2} {M:OneProjection D} (S:OutsideChart M)

theorem profile_parity (c l a b:Word 4→F) (p q s:F)
    (law:∀ (y:Word 4) (u:Word 3),
      heightParity (D.word (M.e (bits2 (u 0) 1,y)) ![u 1,u 2]).val=
        ThreeFibre.value (c y) (hyp4 y+l y) (a y) (b y) p q s u) :
    s=S.alpha := by
  let w:Fin 16:=0
  let y:=S.A.eval (bits4 w)
  refine M.outside_parity_identifies S.alpha (hyp4 y+l y) (c y) (a y) (b y) p q s y (fun t=>?_) (law y)
  have e:(halfSum (S.h w) t:ℤ)=D.layerMass (M.e (bits2 t 1,y)):=by
    simp only [halfSum,Nat.cast_sum,S.heights,layerMass,y]
  rw [←e,Int.cast_natCast]
  apply ZMod.val_injective 2
  rw [ZMod.val_natCast]
  exact S.parity w t

theorem qval (w:Fin 16):(hyp4 (S.A.eval (bits4 w))).val=hyp w.val := by
  have e:=S.form w 0
  rw [M.form,(by decide : anis (bits2 0 1)=1),add_right_inj] at e
  rw [e,numeric_q]

theorem rank_zero_profile (c l a b:Word 4→F) (dl:degreeLE 1 l) (da:degreeLE 1 a) (db:degreeLE 1 b)
    (law:∀ (y:Word 4) (u:Word 3),
      heightParity (D.word (M.e (bits2 (u 0) 1,y)) ![u 1,u 2]).val=
        ThreeFibre.value (c y) (hyp4 y+l y) (a y) (b y) 0 0 0 u) :
    ∃ f:ℕ→List ℕ,
    S.alpha=0 ∧ addProfile S.t S.alpha.val S.d true f∈types S.t ∧
      ∀ w:Fin 16,oddTotal (S.h w)∈f w.val ∧ oddTotal (S.h w)%4=0 := by
  let y (w:Fin 16):=S.A.eval (bits4 w)
  have e0:S.alpha=0:=(profile_parity S c l a b 0 0 0 law).symm
  obtain ⟨i,hi⟩:=affine_index (a ∘ S.A.eval) (degree_aff S.A da)
  obtain ⟨j,hj⟩:=affine_index (b ∘ S.A.eval) (degree_aff S.A db)
  obtain ⟨k,hk⟩:=affine_index (l ∘ S.A.eval) (degree_aff S.A dl)
  let f (w:ℕ):List ℕ:=if affine i.val w=1 ∨ affine j.val w=1 ∨ affine k.val w≠hyp w then [4] else [0,8]
  have coeff (w:Fin 16):(hyp4 (y w)+l (y w)=0 ∧ a (y w)=0 ∧ b (y w)=0) ↔
      ¬(affine i.val w.val=1 ∨ affine j.val w.val=1 ∨ affine k.val w.val≠hyp w.val) := by
    have x:=hi w; have z:=hj w; have kv:=hk w
    change (a (y w)).val=_ at x
    change (b (y w)).val=_ at z
    change (l (y w)).val=_ at kv
    have he:∀ x y a b:F, (x+y=0 ∧ a=0 ∧ b=0) ↔ ¬(a.val=1 ∨ b.val=1 ∨ y.val≠x.val):=by decide
    rw [he,x,z,kv,qval S w]
  have rows (w:Fin 16):oddTotal (S.h w)∈f w.val:=by
    rw [odd_as_mass S w _ (law (y w))]
    have e:=ThreeFibre.low_rank (c (y w)) (hyp4 (y w)+l (y w)) (a (y w)) (b (y w))
    dsimp only at e
    simp only [coeff w] at e
    unfold f
    split <;> rename_i h <;> simp_all only [not_true_eq_false,if_false,not_false_eq_true,if_true,
      List.mem_cons,List.not_mem_nil,or_false]
  have low (w:Fin 16) (lt:mass S.t w.val<4):
      ¬(affine i.val w.val=1 ∨ affine j.val w.val=1 ∨ affine k.val w.val≠hyp w.val) := by
    intro a
    have h:=rows w
    unfold f at h
    rw [if_pos a,List.mem_singleton] at h
    have o:=odd_le S w
    omega
  have n0 (u:Fin 32) (w:Fin 16):affine u.val w.val≤1:=by unfold affine; omega
  have fit:=profile_feasible S true f
  rw [e0,show (0:F).val=0 from rfl] at fit
  refine ⟨f,e0,?_,fun w=>⟨rows w,?_⟩⟩
  · rw [e0,show (0:F).val=0 from rfl]
    exact rankZero_mem S.t i.val j.val k.val S.d i.isLt j.isLt k.isLt S.d12
      (fun w hw lt=>by
        have a:=low ⟨w,hw⟩ lt
        push Not at a
        have ne:affine i.val w≠1:=a.1
        have b:affine i.val w≤1:=n0 i ⟨w,hw⟩
        omega)
      (fun w hw lt=>by
        have a:=low ⟨w,hw⟩ lt
        push Not at a
        have ne:affine j.val w≠1:=a.2.1
        have b:affine j.val w≤1:=n0 j ⟨w,hw⟩
        omega)
      (fun w hw lt=>by have a:=low ⟨w,hw⟩ lt; push Not at a; exact a.2.2) fit
  · have a:=rows w
    unfold f at a
    split at a <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at a <;> omega

theorem rank_two_profile (c l a b:Word 4→F) (p k s:F)
    (dl:degreeLE 1 l) (da:degreeLE 1 a) (db:degreeLE 1 b) (non:p≠0 ∨ k≠0 ∨ s≠0)
    (law:∀ (y:Word 4) (u:Word 3),
      heightParity (D.word (M.e (bits2 (u 0) 1,y)) ![u 1,u 2]).val=
        ThreeFibre.value (c y) (hyp4 y+l y) (a y) (b y) p k s u) :
    ∃ f:ℕ→List ℕ, addProfile S.t S.alpha.val S.d false f∈types S.t ∧
      (∀ w:Fin 16,oddTotal (S.h w)∈f w.val) ∧
      ((addProfile S.t S.alpha.val S.d false f).1=true→
        s=0 ∧ ∀ y:Word 4,a y*k+b y*p=0) := by
  let y (w:Fin 16):=S.A.eval (bits4 w)
  have eq:S.alpha=s:=(profile_parity S c l a b p k s law).symm
  let g (y:Word 4):F:=l y*s+a y*k+b y*p+p*k*s
  have dg:degreeLE 1 g:=
    Binary60.Low.addDeg 1
      (Binary60.Low.addDeg 1
        (Binary60.Low.addDeg 1 (Binary60.Low.mulDeg 1 0 dl (Binary60.Low.constDeg 0 s))
          (Binary60.Low.mulDeg 1 0 da (Binary60.Low.constDeg 0 k)))
        (Binary60.Low.mulDeg 1 0 db (Binary60.Low.constDeg 0 p)))
      (Binary60.Low.constDeg 1 (p*k*s))
  obtain ⟨j,hj⟩:=affine_index (g ∘ S.A.eval) (degree_aff S.A dg)
  let beta (w:ℕ):ℕ:=(S.alpha.val*hyp w+affine j.val w)%2
  let f (w:ℕ):List ℕ:=if beta w=1 then [4] else [2,6]
  have beta_eq (w:Fin 16):
      (ThreeFibre.value (c (y w)) (hyp4 (y w)+l (y w)) (a (y w)) (b (y w)) p k s
        (ThreeFibre.kernel p k s)+c (y w)).val=beta w.val := by
    rw [ThreeFibre.value_kernel]
    have h:(hyp4 (y w)+l (y w))*s+a (y w)*k+b (y w)*p+p*k*s=s*hyp4 (y w)+g (y w):=by
      unfold g; ring
    rw [h,numeric_bit_sum]
    have jv:=hj w
    change (g (y w)).val=_ at jv
    have mul : ∀ a b:F,(a*b).val=a.val*b.val:=by decide
    rw [mul,qval S w,jv,←eq]
  have rows (w:Fin 16):oddTotal (S.h w)∈f w.val:=by
    rw [odd_as_mass S w _ (law (y w))]
    have e:=ThreeFibre.high_rank (c (y w)) (hyp4 (y w)+l (y w)) (a (y w)) (b (y w)) p k s non
    dsimp only at e
    have rel:(ThreeFibre.value (c (y w)) (hyp4 (y w)+l (y w)) (a (y w)) (b (y w)) p k s
        (ThreeFibre.kernel p k s)+c (y w))=1↔beta w.val=1:=by
      rw [←(ZMod.val_injective 2).eq_iff,ZMod.val_one,beta_eq w]
    simp only [rel] at e
    unfold f
    split <;> rename_i h <;> simp only [h,ite_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at e ⊢ <;> exact e
  have low (w:Fin 16) (lt:mass S.t w.val<4):beta w.val=0:=by
    have r:=rows w
    have o:=odd_le S w
    by_cases h:beta w.val=1
    · unfold f at r
      rw [if_pos h,List.mem_singleton] at r
      omega
    · unfold beta at h ⊢
      omega
  have pos (w:Fin 16):0<mass S.t w.val := by
    have r:=rows w
    have o:=odd_le S w
    unfold f at r
    split at r <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at r <;> omega
  have a01:S.alpha.val=0 ∨ S.alpha.val=1:=by have t:=S.alpha.val_lt; omega
  refine ⟨f,rankTwo_mem S.t S.alpha.val j.val S.d a01 j.isLt S.d12
    (fun w hw=>pos ⟨w,hw⟩) (fun w hw=>low ⟨w,hw⟩) (profile_feasible S false f),rows,?_⟩
  intro h
  have first : S.alpha.val=0 := by
    unfold addProfile at h
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have s0:s=0:=(ZMod.val_injective 2) (eq ▸ first)
  refine ⟨s0,fun v=>?_⟩
  let E:Fin 16≃Word 4:=labels.trans S.A.toEquiv
  obtain ⟨w,ev⟩:=E.surjective v
  change y w=v at ev
  have all:= (Bool.and_eq_true_iff.mp h).2
  have p0:=List.all_eq_true.mp all w.val (List.mem_range.mpr w.isLt)
  have f0:f w.val=[2,6]:=beq_iff_eq.mp p0
  have e:beta w.val=0:=by
    unfold f at f0
    by_cases c:beta w.val=1
    · rw [if_pos c] at f0
      contradiction
    · unfold beta at c ⊢
      omega
  have r:=beta_eq w
  simp only [e,ThreeFibre.value_kernel,s0,mul_zero,mul_zero,zero_add,add_zero,ev] at r
  exact ZMod.val_injective 2 r

end Binary57.NineOneAggregate
