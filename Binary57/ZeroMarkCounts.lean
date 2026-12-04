import Binary57.ZeroMarkTransform
import Binary57.PlaneQuadraticCut
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem two_bin (i:ℤ):2*chooseTwo i=i^2-i:=by
  have dv:2∣i*(i-1):=by
    rcases (show 2∣i ∨ 2∣i-1 by omega) with ⟨k,h⟩|⟨k,h⟩
    · exact ⟨k*(i-1),by linear_combination (i-1)*h⟩
    · exact ⟨i*k,by linear_combination i*h⟩
  unfold chooseTwo; rw [Int.mul_ediv_cancel' dv]; ring

theorem aux_nonnegative (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (y:Word 6):0≤D.auxD y:=by
  unfold auxD; split_ifs with z
  · rfl
  · have b:0≤∑ u,D.ht y u:=Finset.sum_nonneg (fun u _=>height_nonneg_word hd ev _ (fun e=>z (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))))
    omega

theorem zero_small_profile (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (hh:h=5 ∨ h=7) (m:D.nConst=2*h+1) (s:D.markSum=0) :
    mass (D.auxG h)=16 ∧ (∑ y,D.excess y)=4 ∧ ∀ y,D.excess y=0 ∨ D.excess y=1 := by
  let b:=D.excess; let g:=D.auxG h; let d:=D.auxD
  have odd:h%2=1:=by omega
  have total:=(D.zero_sum_spectrum hk ev br hr hf h m odd s).1
  have sq:=D.zero_sum_squares hk ev br hr hf hi empty h m odd s; rw [m] at sq
  have g0:((g 0).val:ℤ)=4-rho h:=by
    rcases hh with rfl|rfl <;> simp [g,auxG,qBase,halfBit,aConst,rho] <;> decide
  have sum2:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y (_:y∈(Finset.univ:Finset (Word 6)))=>two_bin (d y))
  rw [←Finset.mul_sum,Finset.sum_sub_distrib] at sum2
  have c6:(∑ y,chooseTwo (d y))=6:=by
    change (∑ y,d y)=20+rho h at total
    change 16*((20+rho h)^2+∑ y,(d y)^2)=_ at sq
    rcases hh with rfl|rfl <;> norm_num [rho] at total sq <;> omega
  obtain ⟨count,cost⟩:=D.aux_cost_formula hk ev br hr h m
  change 2*(∑ y,b y)=(∑ y,D.auxD y)+((g 0).val:ℤ)-↑(mass g) at count
  change 2*((∑ y,b y*(b y-1))+∑ y∈supp g,b y)=(∑ y,chooseTwo (d y))-(∑ y,b y) at cost
  rw [total,g0] at count; rw [c6] at cost
  have nn (y:Word 6):0≤b y:=by have n:=D.aux_nonnegative hd ev y; change 0≤D.auxD y/2; omega
  have np (y:Word 6):0≤b y*(b y-1):=by by_cases z:b y=0; simp [z]; exact mul_nonneg (nn y) (by have n:=nn y; omega)
  have bn:=Finset.sum_nonneg (s:=(Finset.univ:Finset (Word 6))) (fun y _=>nn y)
  have sn:=Finset.sum_nonneg (s:=(Finset.univ:Finset (Word 6))) (fun y _=>np y)
  have an:=Finset.sum_nonneg (s:=supp g) (fun y _=>nn y)
  have options:=quadratic_small_mass g (D.aux_quadratic ev h) (by omega)
  have mass16:mass g=16:=by
    rcases options with o|o|o
    · omega
    · exact o
    · have all:∀ y,b y=0:=fun y=>(Finset.sum_eq_zero_iff_of_nonneg (fun x _=>nn x)).mp (show (∑ t,b t)=0 by omega) y (Finset.mem_univ _)
      simp only [all,zero_mul,Finset.sum_const_zero] at cost; omega
  have small (y:Word 6):b y=0 ∨ b y=1:=by
    have le:=Finset.single_le_sum (s:=Finset.univ) (fun x _=>np x) (Finset.mem_univ y)
    by_contra! no
    have z:2≤b y:=by have n:=nn y; omega
    have l:2≤b y*(b y-1):=by nlinarith [mul_nonneg (sub_nonneg.mpr z) (show 0≤b y-1 by omega)]
    change 2*(∑ y,b y)=_ at count
    have four:(∑ y,b y)=4:=by omega
    rw [four] at cost
    omega
  refine ⟨mass16,?_,small⟩
  change (∑ y,b y)=4; omega
end Binary57.Chart
