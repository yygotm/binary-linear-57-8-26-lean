import Binary57.NineOneWordChart
import Binary57.NineOneGlobalTotals
import Binary57.NineOneOutsideChart
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary57.NineOneAggregate
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

 

def sectionSum {A:Type*} [AddCommMonoid A] (p:F) (f:C→A):A :=
  ∑ y:Word 4,∑ b:F,∑ r:Word 2,f (M.chartWord p y b r)

theorem section_split {A:Type*} [AddCommMonoid A] (f:C→A):
    M.sectionSum 0 f+M.sectionSum 1 f=∑ x:C,f x := by
  rw [M.chart_sum,show (Finset.univ:Finset F)={0,1} by decide,Finset.sum_pair zero_ne_one]
  rfl

theorem section_transport {A:Type*} [AddCommMonoid A] (S:OutsideChart M) (f:C→A):
    M.sectionSum 1 f=∑ w:Fin 16,∑ b:F,∑ r:Word 2,
      f (M.chartWord 1 (S.A.eval (bits4 w)) b r) :=
  (Equiv.sum_comp (labels.trans S.A.toEquiv)
    (fun y=>∑ b:F,∑ r:Word 2,f (M.chartWord 1 y b r))).symm

theorem section_zero_sum {A:Type*} [AddCommMonoid A] (f:C→A):
    M.sectionSum 0 (fun x=>if x=0 then 0 else f x)+
    M.sectionSum 1 (fun x=>if x=0 then 0 else f x)=∑ x∈Finset.univ.erase 0,f x := by
  rw [M.section_split]
  rw [show Finset.univ.erase (0:C)=Finset.univ.filter (fun x:C=>x≠0) from by ext x; simp,
    Finset.sum_filter]
  exact Finset.sum_congr rfl (fun x _=>by by_cases e:x=0 <;> simp [e])

theorem y_zero_height (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (b:F) (r:Word 2) (nz:M.chartWord 0 0 b r≠0):
    height (M.chartWord 0 0 b r).val=1 := by
  rcases Binary60.Low.bitCases b with rfl|rfl
  · have nu:r≠0:=fun e=>nz (e ▸ M.chartWord_zero)
    change D.ht (M.e (bits2 0 0,0)) r=1
    rw [show (bits2 0 0,(0:Word 4))=0 by decide,map_zero]
    exact M.nine_one_root_heights hk hd ev br m r nu
  · change D.ht (M.e (bits2 1 0,0)) r=1
    rw [show bits2 1 0=xy by decide,M.image]
    exact M.nine_one_axis_heights hk ev br m six r

theorem inside_even (y:Word 4) (ny:y≠0) (b:F) (r:Word 2):
    2∣height (M.chartWord 0 y b r).val := by
  have e:=M.parity (bits2 b 0) y ((by decide : ∀ b:F,bits2 b 0=0 ∨ bits2 b 0=xy) b) r
  change ((height (M.chartWord 0 y b r).val:ℤ):F)=spike4 y at e
  rw [spike4,if_neg ny] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e

theorem inside_cut_totals (S:OutsideChart M)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (six:D.aConst M.G.z=6) :
    M.sectionSum 0 (fun x=>if x=0 then 0 else if halfBit x.val=0 then height x.val else 0)=19 ∧
    M.sectionSum 0 (fun x=>if x=0 then 0 else if halfBit x.val=1 then height x.val else 0)=20 := by
  obtain ⟨S0,S1,_⟩:=M.global_totals hk ev hf hi br hr m
  have s0:=M.section_zero_sum (fun x=>if halfBit x.val=0 then height x.val else 0)
  rw [S0] at s0
  have s1:=M.section_zero_sum (fun x=>if halfBit x.val=1 then height x.val else 0)
  rw [S1] at s1
  have out (k:F):
      M.sectionSum 1 (fun x=>if x=0 then 0 else if halfBit x.val=k then height x.val else 0)=
        ∑ w:Fin 16,if NineOneAggregate.q w.val=k.val then (mass S.t w.val:ℤ) else 0 := by
    rw [M.section_transport S]
    apply Finset.sum_congr rfl
    intro w _
    have p (b:F) (r:Word 2):halfBit (M.chartWord 1 (S.A.eval (bits4 w)) b r).val=k ↔ NineOneAggregate.q w.val=k.val := by
      rw [M.chart_q hk ev br,←(ZMod.val_injective 2).eq_iff,(by decide : ∀ b:F,anis (bits2 b 1)=1)]
      have t:=S.form w b
      rw [M.form,(by decide : ∀ b:F,anis (bits2 b 1)=1),add_right_inj] at t
      rw [t,bit_q,numeric_q,NineOneAggregate.q]
    have n (b:F) (r:Word 2):M.chartWord 1 (S.A.eval (bits4 w)) b r≠0:=
      M.chartWord_ne _ _ _ _ (Or.inl one_ne_zero)
    simp only [if_neg (n _ _),p,show ∀ b r,height (M.chartWord 1 (S.A.eval (bits4 w)) b r).val=
      ((S.h w b r).val:ℤ) from fun b r=>(S.heights w b r).symm]
    by_cases e:NineOneAggregate.q w.val=k.val
    · rw [if_pos e, (by simp only [e,ite_true] : (∑ b:F,∑ r:Word 2, (if NineOneAggregate.q w.val=ZMod.val k then ((S.h w b r).val:ℤ) else 0))=(∑ b:F,∑ r:Word 2,((S.h w b r).val:ℤ))), sum_bit]
      simp only [←Nat.cast_sum]
      change (halfSum (S.h w) 0:ℤ)+halfSum (S.h w) 1=(mass S.t w.val:ℤ)
      rw [←Nat.cast_add,S.sum w]
    · simp [e]
  have S16:∀ t:Fin 2,(∑ w:Fin 16,if NineOneAggregate.q w.val=0 then (mass t w.val:ℤ) else 0)=16:=by decide +kernel
  rw [out 0,ZMod.val_zero,S16] at s0
  have whole: M.sectionSum 0 (fun x=>if x=0 then 0 else height x.val)=39 := by
    unfold sectionSum
    have Z (b:F) (r:Word 2):M.chartWord 0 0 b r=0 ↔ b=0 ∧ r=0 := by
      constructor
      · intro e
        have t:M.wordChart (0,0,b,r)=M.wordChart (0,0,0,0):=e.trans M.chartWord_zero.symm
        simpa only [Prod.mk.injEq,true_and,eq_self] using M.wordChart.injective t
      · rintro ⟨rfl,rfl⟩
        exact M.chartWord_zero
    have z:(∑ b:F,∑ r:Word 2,if M.chartWord 0 0 b r=0 then 0 else height (M.chartWord 0 0 b r).val)=7:=by
      have h (b:F) (r:Word 2):
          (if M.chartWord 0 0 b r=0 then 0 else height (M.chartWord 0 0 b r).val)=
            (if b=0 ∧ r=0 then (0:ℤ) else 1):=by
        by_cases eq:M.chartWord 0 0 b r=0
        · rw [if_pos eq,if_pos ((Z b r).mp eq)]
        · rw [if_neg eq,if_neg (fun e=>eq ((Z b r).mpr e)),M.y_zero_height hk hd ev br m six b r eq]
      simp only [h]
      decide
    have tail (y:Word 4) (yn:y≠0):
        (∑ b:F,∑ r:Word 2,if M.chartWord 0 y b r=0 then 0 else height (M.chartWord 0 y b r).val)=
          D.layerMass (M.e (bits2 0 0,y))+D.layerMass (M.e (bits2 1 0,y)):=by
      simp only [if_neg (M.chartWord_ne 0 y _ _ (Or.inr (Or.inl yn))),sum_bit,layerMass]
      rfl
    obtain ⟨i,j,marks,ai,aj,ij,qi,qj,ni,nj,nij⟩:=M.inner_marks hk ev hf hi br hr m six
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (0:Word 4)),z]
    have ht (y:Word 4) (my:y∈Finset.univ.erase (0:Word 4)):
        (∑ b:F,∑ r:Word 2,if M.chartWord 0 y b r=0 then 0 else height (M.chartWord 0 y b r).val)=
        2*(((wPair (M.P i).2 y).val:ℤ)+(wPair (M.P j).2 y).val) := by
      rw [tail y (Finset.mem_erase.mp my).1]
      simpa only [insideBit,zero_mul,zero_add,add_zero,if_pos rfl,if_true,eq_self] using
        M.half_block_mass hk ev br hr m six i j marks ai aj ij qi qj 0 y
    rw [Finset.sum_congr rfl ht,←Finset.mul_sum,Finset.sum_add_distrib]
    have sum : ∀ w:Word 4,w≠0→(∑ y∈Finset.univ.erase (0:Word 4),((wPair w y).val:ℤ))=8:=by decide +kernel
    rw [sum _ ni,sum _ nj]
    decide
  have spl:(M.sectionSum 0 (fun x=>if x=0 then 0 else if halfBit x.val=0 then height x.val else 0))+
      (M.sectionSum 0 (fun x=>if x=0 then 0 else if halfBit x.val=1 then height x.val else 0))=39 := by
    rw [←whole]
    unfold sectionSum
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro r _
    by_cases e:M.chartWord 0 y b r=0
    · simp [e]
    · rcases Binary60.Low.bitCases (halfBit (M.chartWord 0 y b r).val) with h|h <;> simp [e,h]
  constructor <;> omega

end Binary57.Chart.OneProjection
